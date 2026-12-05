import Huang.Descriptions
import Huang.ValuePaths

namespace Huang.Tables
open Communication Transformer
noncomputable section

/-- All storage bounds needed to encode an exact finite dyadic network. The
period is positive and all exponents here count fractional bits. -/
structure Encodable {σ : Type} (T : Transformer σ) (D p pa b : ℕ) : Prop where
  width : T.width ≤ b
  depth : T.layers.length ≤ b
  heads : T.heads ≤ b
  period : 0 < D ∧ D ≤ b
  precision : p ≤ b ∧ pa ≤ b
  periodic : ∀ i, T.position i = T.position (i%D)
  hidden : ∀ l : T.LayerIndex, (T.layers.get l).hidden ≤ b
  radius : ∀ h : T.HeadIndex, (T.atHead h).spec.radius ≤ b
  logits : ∀ h : T.HeadIndex, (T.atHead h).spec.precision = pa
  inputs : ∀ a i, T.embed a i ∈ scalarAlphabet p b
  positions : ∀ i < D, ∀ j, T.position i j ∈ scalarAlphabet p b
  output : ∀ a i, T.readout a i ∈ scalarAlphabet p b
  attention : ∀ h : T.HeadIndex, ∀ i j, (T.atHead h).key i j ∈ scalarAlphabet p b ∧
    (T.atHead h).query i j ∈ scalarAlphabet p b ∧ (T.atHead h).value i j ∈ scalarAlphabet p b
  lag : ∀ h : T.HeadIndex, ∀ j, (T.atHead h).spec.position j ∈ scalarAlphabet p b
  mlp : ∀ l : T.LayerIndex,
    (∀ i j, (T.layers.get l).A i j ∈ scalarAlphabet p b) ∧
    (∀ i j, (T.layers.get l).B i j ∈ scalarAlphabet p b) ∧
    (∀ i, (T.layers.get l).bias i ∈ scalarAlphabet p b)

private def enc (b p : ℕ) (x : ℝ) : Index (2*b) :=
  ⟨min (⌊x * 2^p⌋ + (b:ℤ)).toNat (2*b), by omega⟩

private theorem dec_enc {σ b} (t : Tables σ b) {x : ℝ} (h : x ∈ scalarAlphabet t.paramBits b) :
    t.scalar (enc b t.paramBits x) = x := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hz
  simp only [enc,div_mul_cancel₀ _ (by positivity : (2:ℝ)^t.paramBits.val ≠ 0), Int.floor_intCast, scalar]
  have pos : 0 ≤ z+b := by omega
  have cap : (z+b).toNat ≤ 2*b := by omega
  rw [min_eq_left cap]
  norm_cast
  push_cast
  congr 1
  exact_mod_cast (show (((z+b).toNat:ℤ)-b) = z by omega)

private def tab {d b} (f : Fin d → ℝ) (i : Index b) : ℝ := if h : i.val < d then f ⟨i.val,h⟩ else 0

private def tabMat {a d b} (A : Mat a d) (i j : Index b) : ℝ := tab (fun r => tab (A r) j) i

variable {σ : Type} {T : Transformer σ} {D p pa b : ℕ} (e : Encodable T D p pa b)

private def headCode (l : T.LayerIndex) (j : Index b) : HeadTable b :=
  if hj : j.val < T.heads then
    let h : T.HeadIndex := (l,⟨j.val,hj⟩)
    let a := T.atHead h
    { radius := ⟨a.spec.radius, Nat.lt_succ_of_le (e.radius h)⟩
      key i j := enc b p (tabMat a.key i j)
      query i j := enc b p (tabMat a.query i j)
      value i j := enc b p (tabMat a.value i j)
      lag i := enc b p (a.spec.position i.val) }
  else { radius := 0, key := fun _ _ => 0, query := fun _ _ => 0, value := fun _ _ => 0, lag := fun _ => 0 }

private def layerCode (i : Index b) : LayerTable b :=
  if hi : i.val < T.layers.length then
    let l : T.LayerIndex := ⟨i.val,hi⟩
    let L := T.layers.get l
    { heads := headCode e l
      hidden := ⟨L.hidden, Nat.lt_succ_of_le (e.hidden l)⟩
      A i j := enc b p (tabMat L.A i j)
      B i j := enc b p (tabMat L.B i j)
      bias i := enc b p (tab L.bias i)
      step i := if h : i.val < L.hidden then
        match L.activation ⟨i.val,h⟩ with | .step => true | .relu => false else false }
  else { heads := fun _ => ⟨0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 0⟩, hidden := 0,
         A := fun _ _ => 0, B := fun _ _ => 0, bias := fun _ => 0, step := fun _ => false }

def encode : Tables σ b where
  width := ⟨T.width,by have := e.width; omega⟩
  depth := ⟨T.layers.length,by have := e.depth; omega⟩
  heads := ⟨T.heads,by have := e.heads; omega⟩
  paramBits := ⟨p,by have := e.precision.1; omega⟩
  attBits := ⟨pa,by have := e.precision.2; omega⟩
  periodPred := ⟨D-1,by have := e.period.2; omega⟩
  embed a i := enc b p (tab (T.embed a) i)
  pos i j := enc b p (tab (T.position i.val) j)
  readout a i := enc b p (tab (T.readout a) i)
  layers := layerCode e

private def keyIndex {n : ℕ} (hn : n ≤ b) (i : Fin n) : Index b := ⟨i.val,by have := i.isLt; omega⟩

private theorem tab_at {n : ℕ} (f : Vec n) (hn : n ≤ b) (i : Fin n) :
    tab f (keyIndex hn i) = f i := by simp [tab,keyIndex,i.isLt]
private theorem mat_at {n m : ℕ} (A : Mat n m) (hn : n ≤ b) (hm : m ≤ b) (i : Fin n) (j : Fin m) :
    tabMat A (keyIndex hn i) (keyIndex hm j) = A i j := by simp [tabMat,tab_at]

private theorem same_layer {d H : ℕ} (X Y : Layer d H) (hc : X.hidden = Y.hidden)
    (heads : X.heads = Y.heads)
    (A : ∀ i j, X.A i j = Y.A (Fin.cast hc i) j)
    (B : ∀ i j, X.B i j = Y.B i (Fin.cast hc j))
    (bias : ∀ i, X.bias i = Y.bias (Fin.cast hc i))
    (act : ∀ i, X.activation i = Y.activation (Fin.cast hc i)) : X = Y := by
  cases X
  cases Y
  dsimp only at *
  cases hc
  cases heads
  congr 1 <;> first
  | exact funext (fun i => funext (A i))
  | exact funext (fun i => funext (B i))
  | exact funext bias
  | exact funext act

private theorem same_spec (a b : HeadSpec) (hp : a.precision = b.precision) (hr : a.radius = b.radius)
    (hf : ∀ j, a.position j = b.position j) : a = b := by
  cases a; cases b; dsimp only at *; subst_vars; congr 1; exact funext hf

private theorem code_layer (l : T.LayerIndex) :
    (encode e).decodeLayer (keyIndex e.depth l) = T.layers.get l := by
  let L := T.layers.get l
  let dl := (encode e).decodeLayer (keyIndex e.depth l)
  have hc : dl.hidden = L.hidden := by simp [dl,L,decodeLayer,encode,layerCode,keyIndex,l.isLt]
  have heads (a : Fin T.heads) : dl.heads a = L.heads a := by
    let h : T.HeadIndex := (l,a)
    have scalar {x : ℝ} (hx : x ∈ scalarAlphabet p b) : (encode e).scalar (enc b p x) = x := dec_enc _ hx
    have coeff (A : Mat T.width T.width) (ha : ∀ i j, A i j ∈ scalarAlphabet p b) :
        (encode e).matrix (fun i j => enc b p (tabMat A i j)) (u:=(encode e).width) (v:=(encode e).width) = A := by
      ext i j
      change (encode e).scalar (enc b p (tabMat A (keyIndex e.width i) (keyIndex e.width j))) = _
      rw [mat_at]; exact scalar (ha i j)
    have hh := e.attention h
    change AttentionHead.mk _ _ _ _ = AttentionHead.mk (T.atHead h).key (T.atHead h).query (T.atHead h).value (T.atHead h).spec
    congr 1
    · simpa only [dl,decodeLayer,encode,layerCode,keyIndex,l.isLt,dif_pos,headCode,widen,a.isLt,h] using coeff _ (fun i j => (hh i j).1)
    · simpa only [dl,decodeLayer,encode,layerCode,keyIndex,l.isLt,dif_pos,headCode,widen,a.isLt,h] using coeff _ (fun i j => (hh i j).2.1)
    · simpa only [dl,decodeLayer,encode,layerCode,keyIndex,l.isLt,dif_pos,headCode,widen,a.isLt,h] using coeff _ (fun i j => (hh i j).2.2)
    · apply same_spec
      · exact (e.logits h).symm
      · simp [dl,decodeLayer,encode,layerCode,keyIndex,l.isLt,headCode,widen,a.isLt,h]
      · intro j
        simp only [dl,decodeLayer,encode,layerCode,keyIndex,l.isLt,dif_pos,headCode,widen,a.isLt]
        by_cases hj : j < (T.atHead h).spec.radius
        · rw [dif_pos hj]
          exact scalar (e.lag h j)
        · rw [dif_neg hj,(T.atHead h).spec.local' j (by omega)]
  have lc : (encode e).layers (keyIndex e.depth l) =
      {heads := headCode e l, hidden := ⟨L.hidden,Nat.lt_succ_of_le (e.hidden l)⟩,
       A := fun i j => enc b p (tabMat L.A i j), B := fun i j => enc b p (tabMat L.B i j),
       bias := fun i => enc b p (tab L.bias i),
       step := fun i => if h : i.val < L.hidden then (match L.activation ⟨i.val,h⟩ with | .step => true | .relu => false) else false} := by
    simp [encode,layerCode,keyIndex,l.isLt,L]
  refine same_layer dl L hc (funext heads) ?_ ?_ ?_ ?_
  · intro i j
    have le : i.val < L.hidden := hc ▸ i.isLt
    have eq : dl.A i j = (encode e).scalar (enc b p (L.A (Fin.cast hc i) j)) := by
      simp only [dl,decodeLayer,matrix,lc,tabMat,tab,widen,le,show j.val < T.width from j.isLt,dif_pos]
      rfl
    exact eq.trans (dec_enc _ ((e.mlp l).1 _ j))
  · intro i j
    have le : j.val < L.hidden := hc ▸ j.isLt
    have eq : dl.B i j = (encode e).scalar (enc b p (L.B i (Fin.cast hc j))) := by
      simp only [dl,decodeLayer,matrix,lc,tabMat,tab,widen,le,show i.val < T.width from i.isLt,dif_pos]
      rfl
    exact eq.trans (dec_enc _ ((e.mlp l).2.1 i _))
  · intro i
    have le : i.val < L.hidden := hc ▸ i.isLt
    have eq : dl.bias i = (encode e).scalar (enc b p (L.bias (Fin.cast hc i))) := by
      simp only [dl,decodeLayer,lc,tab,widen,le,dif_pos]
      rfl
    exact eq.trans (dec_enc _ ((e.mlp l).2.2 _))
  · intro i
    have le : i.val < L.hidden := hc ▸ i.isLt
    simp only [dl,decodeLayer,lc,widen,le,dif_pos]
    change (if (match L.activation (Fin.cast hc i) with | .step => true | .relu => false) = true then Activation.step else Activation.relu) = _
    cases L.activation (Fin.cast hc i) <;> rfl

theorem decode_encode : (encode e).decode = T := by
  have period : D-1+1 = D := by have := e.period.1; omega
  have scalar {x : ℝ} (hx : x ∈ scalarAlphabet p b) : (encode e).scalar (enc b p x) = x := dec_enc _ hx
  have embed a i : (encode e).decode.embed a i = T.embed a i := by
    change (encode e).scalar (enc b p (tab (T.embed a) (keyIndex e.width i))) = _
    rw [tab_at]; exact scalar (e.inputs a i)
  have pos j i : (encode e).decode.position j i = T.position j i := by
    change (encode e).scalar (enc b p (tab (T.position (j%(D-1+1))) (keyIndex e.width i))) = _
    rw [tab_at,period,scalar (e.positions _ (Nat.mod_lt _ e.period.1) _), ← e.periodic]
  have out a i : (encode e).decode.readout a i = T.readout a i := by
    change (encode e).scalar (enc b p (tab (T.readout a) (keyIndex e.width i))) = _
    rw [tab_at]; exact scalar (e.output a i)
  have layers : (encode e).decode.layers = T.layers := by
    apply List.ext_getElem
    · simp [decode,encode]
    · intro i h1 h2
      simpa only [decode,List.getElem_ofFn,List.get_eq_getElem] using code_layer e ⟨i,h2⟩
  change Transformer.mk T.width T.heads (encode e).decode.embed (encode e).decode.position
    (encode e).decode.layers (encode e).decode.readout = T
  rw [funext (fun a => funext (embed a)), funext (fun j => funext (pos j)), layers, funext (fun a => funext (out a))]

end
end Huang.Tables

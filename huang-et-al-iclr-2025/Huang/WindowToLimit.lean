import Huang.WindowBounds

namespace Huang.Restriction
open Transformer
variable {σ : Type} (T : Transformer σ) (S : Finset (Fin T.width))

def oldLayer (l : (model T S).LayerIndex) : T.LayerIndex := ⟨l.val,by simpa [model] using l.isLt⟩
def oldHead (h : (model T S).HeadIndex) : T.HeadIndex := (oldLayer T S h.1,h.2)

theorem layer_get (l : (model T S).LayerIndex) :
    (model T S).layers.get l = layer S (T.layers.get (oldLayer T S l)) := by simp [model,oldLayer,List.get_eq_getElem]
theorem head_get (h : (model T S).HeadIndex) : (model T S).atHead h = head S (T.atHead (oldHead T S h)) := by
  simp only [atHead,layer_get]; rfl

end Huang.Restriction

namespace Huang.PeriodicLift
open Transformer Communication LagLift
noncomputable section

theorem active_layer {d H : ℕ} (p : ℕ → Vec d) (D R : ℕ) (L : Layer d H) :
    (layer p D R L).activeUnits = L.activeUnits := by
  ext i
  simp only [Layer.activeUnits,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨j,h⟩|h|⟨j,h⟩)
    · induction j using Fin.addCases with
      | left j => exact Or.inl ⟨j,by simpa [layer,LagLift.layer,padRows] using h⟩
      | right j => simp [layer,LagLift.layer,padRows] at h
    · exact Or.inr (Or.inl h)
    · induction j using Fin.addCases with
      | left j => exact Or.inr (Or.inr ⟨j,by simpa [layer,LagLift.layer,padCols] using h⟩)
      | right j => simp [layer,LagLift.layer,padCols] at h
  · rintro (⟨j,h⟩|h|⟨j,h⟩)
    · exact Or.inl ⟨j.castAdd D,by simpa [layer,LagLift.layer,padRows] using h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j.castAdd D,by simpa [layer,LagLift.layer,padCols] using h⟩)

variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ] {M : Margins} {policy : PrecisionRule} {w : ℕ}

theorem compact_code (t : FiniteTransformer σ policy M w) {K b D R : ℕ} (B : Budget t K)
    (hd : 0 < D) (dw : D ≤ w) (rw' : R ≤ w)
    (width : (keepSet t.model D).card ≤ b) (depth : K ≤ b) (period : D ≤ b) (rad : R ≤ b)
    (prec : 4*K ≤ b) (mlp : 3*K^2*(2^K)^2 ≤ b) (alphabet : alphabetBound K ≤ b) :
    ∃ q : Tables σ b, q.decode = Restriction.model (model t.model D R) (keepSet t.model D) := by
  let T := t.model
  let N := model T D R
  let S := keepSet T D
  let C := Restriction.model N S
  obtain ⟨input,pos,out,headBounds,layers,zero,one⟩ := full_alphabet t B dw rw' hd alphabet
  have e : Tables.Encodable C D (4*t.paramBits) t.attBits b := by
    refine ⟨width,?_,B.heads.trans depth,⟨hd,period⟩,⟨(Nat.mul_le_mul_left _ B.param).trans prec,B.att.trans depth⟩,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [C,N,Restriction.model,model,List.length_map] using B.depth.trans depth
    · intro i
      simp only [C,N,Restriction.model,model,Nat.mod_mod]
    · intro l
      change ((Restriction.model N S).layers.get l).hidden ≤ b
      rw [Restriction.layer_get]
      let m := Restriction.oldLayer N S l
      change (N.layers.get m).activeUnits.card ≤ b
      rw [layer_get,active_layer]
      let a := oldLayer T D R m
      have g := t.grid.2.2.2.2 a
      exact (active_count _ g.1 g.2.2 g.2.1 (B.A a) (B.B a) (B.bias a)).trans
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega : 0 < 2) B.param) 2)).trans mlp)
    · intro h
      rw [Restriction.head_get]
      change (N.atHead (Restriction.oldHead N S h)).spec.radius ≤ b
      rw [head_get]; exact rad
    · intro h
      rw [Restriction.head_get]
      change (N.atHead (Restriction.oldHead N S h)).spec.precision = _
      rw [head_get]; exact t.logits _
    · exact fun a i => input a (Restriction.idx S i)
    · exact fun j _ i => pos j (Restriction.idx S i)
    · exact fun a i => out a (Restriction.idx S i)
    · intro h i j
      rw [Restriction.head_get]
      obtain ⟨gram,value,_⟩ := headBounds (Restriction.oldHead N S h)
      refine ⟨?_, gram (Restriction.idx S i) (Restriction.idx S j),value (Restriction.idx S i) (Restriction.idx S j)⟩
      change (1 : Mat S.card S.card) i j ∈ _
      rw [Matrix.one_apply]; split <;> assumption
    · intro h
      rw [Restriction.head_get]
      exact (headBounds (Restriction.oldHead N S h)).2.2
    · intro l
      rw [Restriction.layer_get]
      let m := Restriction.oldLayer N S l
      let U := (N.layers.get m).activeUnits
      obtain ⟨a,b,c⟩ := layers m
      exact ⟨fun i j => a (Restriction.idx U i) (Restriction.idx S j),
        fun i j => b (Restriction.idx S i) (Restriction.idx U j),fun i => c (Restriction.idx U i)⟩
  exact ⟨Tables.encode e,Tables.decode_encode e⟩

private def emptyModel (σ : Type) : Transformer σ :=
  ⟨0,0,fun _ => 0,fun _ => 0,[],fun _ => 0⟩

omit [Fintype σ] [LinearOrder σ] [Nonempty σ] in
private theorem empty_scores (T : Transformer σ) (hd : T.width = 0) (s : σ) : T.scores s = .const 0 := by
  unfold scores linear
  have q : List.finRange T.width = [] := List.eq_nil_of_length_eq_zero (by simp [hd])
  rw [q]; rfl

private theorem empty_replay (t : FiniteTransformer σ policy M w) {k b : ℕ} (hb : 0 < b)
    (hd : t.model.width = 0) (kw : k ≤ w) :
    ∃ q : Tables σ b, q.decode.ValidThrough M k ∧ (windows σ policy M).Fits t (q.decode.eval 0) k := by
  let E := emptyModel σ
  have e : Tables.Encodable E 1 0 0 b :=
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,⟨by decide,hb⟩,⟨Nat.zero_le _,Nat.zero_le _⟩,fun _ => rfl,
     fun l => Fin.elim0 l,fun h => Fin.elim0 h.1,fun h => Fin.elim0 h.1,
     fun _ i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,
     fun h => Fin.elim0 h.1,fun h => Fin.elim0 h.1,fun l => Fin.elim0 l⟩
  refine ⟨Tables.encode e,?_⟩
  rw [Tables.decode_encode]
  have eq (s : σ) : E.scores s = t.model.scores s := (empty_scores E rfl s).trans (empty_scores _ hd s).symm
  constructor
  · intro l r sz inside a b hv
    simpa only [eq] using t.margins l r sz (inside.trans kw) a b hv
  · intro x _ o _
    change t.model.eval o x = E.eval 0 x
    unfold Transformer.eval
    simp only [empty_scores _ hd,empty_scores E rfl,Expr.left,Expr.right]

/-- Every sufficiently large bounded ordinary model with local raw scores
and periodic value-path products admits a description from one finite table
type. The bound also covers the active dimensions and MLP widths. -/
theorem windowToLimit (M : Margins) : WindowToLimit σ .separate M := by
  intro C R D hd
  let K := ⌈C⌉₊
  obtain ⟨width,hw⟩ := width_bound (σ:=σ) (policy:=.separate) (M:=M) K D
  let b := width + K + D + R + 4*K + 3*K^2*(2^K)^2 + alphabetBound K + 1
  refine ⟨b,max D R,fun n late t bound localRaw period => ?_⟩
  have cap := bound.trans (Nat.le_ceil C)
  have dn : D ≤ 3*n.val := by omega
  have rn : R ≤ 3*n.val := by omega
  by_cases zero : t.model.width = 0
  · obtain ⟨q,hv,hf⟩ := empty_replay t (b:=b) (by dsimp [b]; omega) zero (show 2*n.val ≤ 3*n.val by omega)
    exact ⟨q,trivial,hv,hf⟩
  · have sz : 0 < t.model.width := by omega
    obtain ⟨_,v,fit⟩ := witness M t (k:=2*n.val) (by omega) sz hd dn rn period localRaw
    obtain ⟨q,eq⟩ := compact_code t (b:=b) (budget t K cap) hd dn rn (le_trans (hw t dn cap) (by dsimp [b]; omega))
      (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
    let cover := covered t.model D hd R
    refine ⟨q,trivial,?_,?_⟩
    · rw [eq]; exact Restriction.valid cover M (show 0 < t.model.width+D by omega) v
    · intro x hx o ho
      rw [eq,Restriction.eval cover M x 0]
      exact fit x hx o ho

end
end Huang.PeriodicLift

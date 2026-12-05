import Huang.LagBounds

namespace Huang.LagLift
open Transformer Communication
noncomputable section

theorem block_product {a b d e f g} (A : Mat a b) (B : Mat d e) (C : Mat b f) (D : Mat e g) :
    block A B * block C D = block (A*C) (B*D) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_add (a:=b) (b:=e)]

theorem block_transpose {a b d e} (A : Mat a b) (B : Mat d e) :
    (block A B).transpose = block A.transpose B.transpose := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [block, Matrix.transpose_apply]

theorem block_one (d w : ℕ) : block (1 : Mat d d) (1 : Mat w w) = 1 := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [block, Matrix.one_apply, Fin.ext_iff] <;> split <;> simp_all <;> omega

def bitMatrix (w : ℕ) (b : Bool) : Mat w w := if b then 1 else 0

theorem paths {d H : ℕ} (ls : List (Layer d H)) (w : ℕ) {S : Mat (d+w) (d+w)}
    (hs : S ∈ valuePaths (ls.map (layer w))) :
    ∃ U ∈ valuePaths ls, ∃ b : Bool, S = block U (bitMatrix w b) := by
  induction ls generalizing S with
  | nil => exact ⟨1,rfl,true,(show S = 1 from hs).trans (block_one ..).symm⟩
  | cons L ls ih =>
    rcases hs with hs | ⟨U,hu,h,rfl⟩
    · obtain ⟨V,hV,b,rfl⟩ := ih hs
      exact ⟨V,Or.inl hV,b,rfl⟩
    · obtain ⟨V,hV,b,rfl⟩ := ih hu
      refine ⟨V * (L.heads h).value, Or.inr ⟨V,hV,h,rfl⟩, false, ?_⟩
      change block V _ * block _ 0 = _
      rw [block_product, Matrix.mul_zero]
      rfl

theorem marker_pair {w i j : ℕ} (hi : i < w) (hj : j < w) (f : ℕ → ℝ) :
    dot (marker w i) ((band w f).mulVec (marker w j)) = if i ≤ j then f (j-i) else 0 := by
  by_cases le : i ≤ j
  · rw [if_pos le, marker_read hi hj le]
  · have eq {k : Fin w} : marker w k.val = Pi.single k 1 := by
      funext a
      simp [marker, Pi.single_apply, Fin.ext_iff]
    change dot (marker w (⟨i,hi⟩ : Fin w).val) ((band w f).mulVec (marker w (⟨j,hj⟩ : Fin w).val)) = _
    rw [eq,eq]
    change Pi.single _ (1:ℝ) ⬝ᵥ _ = _
    rw [single_dotProduct, Matrix.mulVec_single]
    simp [band, Fin.le_def, le]

variable {σ : Type} (T : Transformer σ) (w : ℕ)

def oldLayer (l : (model w T).LayerIndex) : T.LayerIndex := ⟨l.val, by simpa [model] using l.isLt⟩
def oldHead (h : (model w T).HeadIndex) : T.HeadIndex := (oldLayer T w h.1,h.2)

theorem layer_get (l : (model w T).LayerIndex) :
    (model w T).layers.get l = layer w (T.layers.get (oldLayer T w l)) := by
  simp [model, oldLayer, List.get_eq_getElem]

theorem head_get (h : (model w T).HeadIndex) :
    (model w T).atHead h = head w (T.atHead (oldHead T w h)) := by
  simp only [atHead, layer_get]; rfl

theorem ordinary (h : (model w T).HeadIndex) (j : ℕ) : ((model w T).atHead h).spec.position j = 0 := by
  rw [head_get]; rfl

theorem append_grid {p : ℕ} {a b : ℕ} (x : Vec a) (y : Vec b) (hx : ∀ i, OnGrid p (x i)) (hy : ∀ i, OnGrid p (y i)) :
    ∀ i, OnGrid p (Fin.append x y i) := by
  intro i
  induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> first | apply hx | apply hy

theorem block_grid {p : ℕ} {a b d e : ℕ} (A : Mat a b) (B : Mat d e) (hA : ∀ i j, OnGrid p (A i j))
    (hB : ∀ i j, OnGrid p (B i j)) : ∀ i j, OnGrid p (block A B i j) := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa only [block, Fin.append_left] using append_grid (A i) (0 : Vec e) (hA i) (fun _ => OnGrid.zero p)
  | right i => simpa only [block, Fin.append_right] using append_grid (0 : Vec b) (B i) (fun _ => OnGrid.zero p) (hB i)

theorem grid {p : ℕ} (g : T.ParametersOnGrid w p) (φ : ∀ h j, OnGrid p ((T.atHead h).spec.position j)) :
    (model w T).ParametersOnGrid w p := by
  have one : OnGrid p 1 := (show OnGrid 0 1 from ⟨1,by norm_num⟩).mono (Nat.zero_le p)
  have binary (v : ℝ) (h : v = 0 ∨ v = 1) : OnGrid p v := h.elim (fun e => e ▸ OnGrid.zero p) (fun e => e ▸ one)
  refine ⟨fun a => append_grid _ _ (g.1 a) (fun _ => OnGrid.zero p), fun j hj =>
    append_grid _ _ (g.2.1 j hj) (fun k => binary _ (by by_cases h : k.val = j <;> simp [marker,h])),
    fun s => append_grid _ _ (g.2.2.1 s) (fun _ => OnGrid.zero p), ?_, ?_⟩
  · intro h i j
    rw [head_get]
    let a := oldHead T w h
    refine ⟨block_grid _ _ (fun i j => (g.2.2.2.1 a i j).1) (fun i j => binary _ ?_) i j,
      block_grid _ _ (fun i j => (g.2.2.2.1 a i j).2.1) (fun i j => ?_) i j,
      block_grid _ _ (fun i j => (g.2.2.2.1 a i j).2.2) (fun _ _ => OnGrid.zero p) i j⟩
    · by_cases h : i = j <;> simp [Matrix.one_apply,h]
    · unfold band; split <;> first | exact φ a _ | exact OnGrid.zero p
  · intro l
    rw [layer_get]
    obtain ⟨hA,hB,hb⟩ := g.2.2.2.2 (oldLayer T w l)
    exact ⟨fun i => append_grid _ _ (hA i) (fun _ => OnGrid.zero p),
      (by intro i; induction i using Fin.addCases <;> simp only [layer, padCols, Fin.append_left, Fin.append_right]; exacts [hB _, fun _ => OnGrid.zero p]), hb⟩

end
end Huang.LagLift

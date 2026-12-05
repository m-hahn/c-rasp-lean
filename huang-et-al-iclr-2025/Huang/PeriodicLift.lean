import Huang.LagParameters
import Huang.Replay

/-! Replay a finite transformer's positional products using one period of its
positional vectors. A permanent residue coordinate cancels their raw product.
The finite lag table supplies the original raw product at storage precision
four times the source precision, retaining the original head rounding. -/

namespace Huang.PeriodicLift
open Transformer Communication LagLift
noncomputable section

def pair {d} (a : AttentionHead d) (p : ℕ → Vec d) (i j : ℕ) := Replay.act a (p i) (p j)

def cancel {d} (a : AttentionHead d) (p : ℕ → Vec d) (D : ℕ) : Mat D D :=
  fun i j => -(pair a p i.val j.val)

def head {d} (p : ℕ → Vec d) (D R : ℕ) (a : AttentionHead d) : AttentionHead (d+D) where
  key := block a.key 1
  query := block a.query (cancel a p D)
  value := block a.value 0
  spec := { precision := a.spec.precision, radius := R,
            position := fun j => if j < R then pair a p 0 j else 0,
            local' := fun j hj => if_neg (by omega) }

def layer {d H} (p : ℕ → Vec d) (D R : ℕ) (L : Layer d H) : Layer (d+D) H :=
  { LagLift.layer D L with heads := fun h => head p D R (L.heads h) }

def model {σ} (T : Transformer σ) (D R : ℕ) : Transformer σ :=
  { LagLift.model D T with
    position := fun i => Fin.append (T.position (i%D)) (marker D (i%D))
    layers := T.layers.map (layer T.position D R) }

theorem marker_matrix {D i j : ℕ} (f : Mat D D) (hi : i < D) (hj : j < D) :
    dot (marker D i) (f.mulVec (marker D j)) = f ⟨i,hi⟩ ⟨j,hj⟩ := by
  have eq {k : Fin D} : marker D k.val = Pi.single k 1 := by
    funext a
    simp [marker, Pi.single_apply, Fin.ext_iff]
  change dot (marker D (⟨i,hi⟩ : Fin D).val) (f.mulVec (marker D (⟨j,hj⟩ : Fin D).val)) = _
  rw [eq,eq]
  change Pi.single _ (1:ℝ) ⬝ᵥ _ = _
  rw [single_dotProduct, Matrix.mulVec_single]
  simp

theorem pair_grid {σ} (T : Transformer σ) {w p i j : ℕ} (g : T.ParametersOnGrid w p)
    (hi : i < w) (hj : j < w) (h : T.HeadIndex) : OnGrid (4*p) (pair (T.atHead h) T.position i j) := by
  rw [show 4*p = (p+p)+(p+p) by omega]
  unfold pair Replay.act dot Matrix.mulVec dotProduct
  apply OnGrid.sum
  intro k _
  exact ((OnGrid.sum _ _ (fun a _ => ((g.2.2.2.1 h k a).1).mul (g.2.1 i hi a))).mul
    (OnGrid.sum _ _ (fun a _ => ((g.2.2.2.1 h k a).2.1).mul (g.2.1 j hj a))))

theorem neg_grid {p x} (h : OnGrid p x) : OnGrid p (-x) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨-z,by push_cast; ring⟩

/-- After cancellation the query and key residue vectors contribute exactly
zero for every pair, including pairs in distinct repetitions of a period. -/
theorem cancel_pair {d D R : ℕ} (hd : 0 < D) (p : ℕ → Vec d) (a : AttentionHead d) (i j : ℕ) :
    Replay.act (head p D R a) (Fin.append (p (i%D)) (marker D (i%D)))
      (Fin.append (p (j%D)) (marker D (j%D))) = 0 := by
  unfold Replay.act head
  rw [block_mul, block_mul, Matrix.one_mulVec, dot_append, marker_matrix _ (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)]
  exact add_neg_cancel _

variable {σ : Type} (T : Transformer σ) (D R : ℕ)

def oldLayer (l : (model T D R).LayerIndex) : T.LayerIndex := ⟨l.val, by simpa [model] using l.isLt⟩
def oldHead (h : (model T D R).HeadIndex) : T.HeadIndex := (oldLayer T D R h.1,h.2)

theorem layer_get (l : (model T D R).LayerIndex) :
    (model T D R).layers.get l = layer T.position D R (T.layers.get (oldLayer T D R l)) := by
  simp [model, oldLayer, List.get_eq_getElem]
  rfl

theorem head_get (h : (model T D R).HeadIndex) :
    (model T D R).atHead h = head T.position D R (T.atHead (oldHead T D R h)) := by
  simp only [atHead, layer_get]; rfl

theorem parameters {w p pa : ℕ} (hd : 0 < D) (dw : D ≤ w) (rw' : R ≤ w)
    (g : T.ParametersOnGrid w p) (bits : ∀ h : T.HeadIndex, (T.atHead h).spec.precision = pa) :
    LimitParameters .separate (model T D R) := by
  have one : OnGrid (4*p) 1 := (show OnGrid 0 1 from ⟨1,by norm_num⟩).mono (by omega)
  have fine := g.mono (show p ≤ 4*p by omega)
  refine ⟨⟨⟨D,hd⟩,fun i => by simp [model]⟩,4*p,pa,trivial,?_,?_⟩
  · intro n
    refine ⟨fun a => append_grid _ _ (fine.1 a) (fun _ => OnGrid.zero _), fun i _ =>
      append_grid _ _ (fine.2.1 _ ((Nat.mod_lt _ hd).trans_le dw)) (fun k => ?_),
      fun s => append_grid _ _ (fine.2.2.1 s) (fun _ => OnGrid.zero _), ?_, ?_⟩
    · change OnGrid _ (if k.val = i%D then 1 else 0)
      split <;> first | exact one | exact OnGrid.zero _
    · intro h i j
      rw [head_get]
      let a := oldHead T D R h
      refine ⟨block_grid _ _ (fun i j => (fine.2.2.2.1 a i j).1) (fun i j => ?_) i j,
        block_grid _ _ (fun i j => (fine.2.2.2.1 a i j).2.1) (fun i j =>
          neg_grid (pair_grid T g (i.isLt.trans_le dw) (j.isLt.trans_le dw) a)) i j,
        block_grid _ _ (fun i j => (fine.2.2.2.1 a i j).2.2) (fun _ _ => OnGrid.zero _) i j⟩
      simp only [Matrix.one_apply]; split <;> first | exact one | exact OnGrid.zero _
    · intro l
      rw [layer_get]
      obtain ⟨a,b,c⟩ := fine.2.2.2.2 (oldLayer T D R l)
      exact ⟨fun i => append_grid _ _ (a i) (fun _ => OnGrid.zero _),
        (by intro i; induction i using Fin.addCases <;> simp only [layer, LagLift.layer, padCols, Fin.append_left, Fin.append_right]; exacts [b _, fun _ => OnGrid.zero _]), c⟩
  · intro h
    rw [head_get]
    refine ⟨bits _,fun j => ?_⟩
    change OnGrid _ (if j < R then _ else 0)
    split
    · exact pair_grid T g (by omega) (by omega) _
    · exact OnGrid.zero _

end
end Huang.PeriodicLift

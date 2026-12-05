import Huang.LagParameters

namespace Huang.LagLift
open Transformer Communication
noncomputable section

variable {σ : Type} (T : Transformer σ) (w : ℕ)

theorem alpha_block (h : (model w T).HeadIndex) (S U : Mat T.width T.width) (B D : Mat w w)
    (u v : Vec T.width) (x y : Vec w) :
    (model w T).alpha h (block S B) (block U D) (Fin.append u x) (Fin.append v y) =
      T.alpha (oldHead T w h) S U u v +
      dot (B.mulVec x) ((band w (T.atHead (oldHead T w h)).spec.position).mulVec (D.mulVec y)) := by
  unfold alpha
  rw [head_get, block_mul S B u x, block_mul U D v y]
  change dot ((block _ 1).mulVec (Fin.append _ _)) ((block _ _).mulVec (Fin.append _ _)) = _
  rw [block_mul, block_mul, Matrix.one_mulVec, dot_append]

theorem source_split {v} (h : (model w T).source v) :
    ∃ u, T.source u ∧ v = Fin.append u 0 := by
  rcases h with ⟨a,rfl⟩ | ⟨l,j,hj⟩
  · exact ⟨T.embed a,Or.inl ⟨a,rfl⟩,rfl⟩
  · generalize he : (model w T).layers.get l = L at j hj
    obtain rfl := he.symm.trans (layer_get T w l)
    let u : Vec T.width := fun i => (T.layers.get (oldLayer T w l)).B i j
    refine ⟨u,Or.inr ⟨oldLayer T w l,j,fun _ => rfl⟩,funext (fun i => (hj i).trans ?_)⟩
    induction i using Fin.addCases <;> simp [layer, padCols, u]

theorem row_split {v} (h : (model w T).readRow v) :
    ∃ u, T.readRow u ∧ v = Fin.append u 0 := by
  rcases h with ⟨a,rfl⟩ | ⟨l,j,rfl⟩
  · exact ⟨T.readout a,Or.inl ⟨a,rfl⟩,rfl⟩
  · generalize he : (model w T).layers.get l = L at j ⊢
    obtain rfl := he.symm.trans (layer_get T w l)
    exact ⟨_,Or.inr ⟨oldLayer T w l,j,rfl⟩,rfl⟩

theorem invariant (inv : T.Invariant w) : (model w T).Invariant w := by
  constructor
  · intro h S hs U hu
    obtain ⟨s,hS,b,rfl⟩ := paths T.layers w hs
    obtain ⟨t,hU,d,rfl⟩ := paths T.layers w hu
    obtain ⟨two,one⟩ := inv.1 (oldHead T w h) s hS t hU
    constructor
    · intro i j o hi hj
      change (model w T).alpha _ _ _ (Fin.append _ _) (Fin.append _ _) =
        (model w T).alpha _ _ _ (Fin.append _ _) (Fin.append _ _)
      rw [alpha_block, alpha_block, two i j o hi hj]
      congr 1
      cases b <;> cases d <;> simp only [bitMatrix, Bool.false_eq_true, if_false, if_true,
        Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] <;> try solve | simp [dot]
      rw [marker_pair (by omega : i < w) (by omega : j < w), marker_pair hi hj]
      simp [show j+o-(i+o) = j-i by omega]
    · intro v hv i j hi hj
      obtain ⟨u,hSource,rfl⟩ := source_split T w hv
      have hh := one u hSource i j hi hj
      change (model w T).alpha _ _ _ (Fin.append _ _) (Fin.append _ _) =
          (model w T).alpha _ _ _ (Fin.append _ _) (Fin.append _ _) ∧
        (model w T).alpha _ _ _ (Fin.append _ _) (Fin.append _ _) =
          (model w T).alpha _ _ _ (Fin.append _ _) (Fin.append _ _)
      simp only [alpha_block, Matrix.mulVec_zero, dot, Pi.zero_apply, zero_mul,
        mul_zero, Finset.sum_const_zero, add_zero]
      exact hh
  · intro S hs v hv i j hi hj
    obtain ⟨s,hS,b,rfl⟩ := paths T.layers w hs
    obtain ⟨u,hSource,rfl⟩ := row_split T w hv
    change dot (Fin.append u 0) ((block s _).mulVec (Fin.append (T.position i) _)) =
      dot (Fin.append u 0) ((block s _).mulVec (Fin.append (T.position j) _))
    rw [block_mul, block_mul, dot_append, dot_append]
    simp only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact inv.2 s hS u hSource i j hi hj

theorem raw_eq (h : (model w T).HeadIndex) (j : ℕ) (hj : j < w) :
    (model w T).raw h j = T.raw (oldHead T w h) j + (T.atHead (oldHead T w h)).spec.position j := by
  unfold raw
  rw [head_get]
  change dot ((block _ 1).mulVec (Fin.append _ _)) ((block _ _).mulVec (Fin.append _ _)) = _
  rw [block_mul, block_mul, Matrix.one_mulVec, dot_append, marker_read (by omega) hj (Nat.zero_le _), Nat.sub_zero]

end
end Huang.LagLift

import Huang.Layers
import Huang.ValuePaths

/-! A residual stream in coordinates given by token vectors, positional
vectors acted on by value paths, and MLP columns. The unmodified positional
vector is kept separate so that its raw score can be stored in a lag table. -/
namespace Huang.Replay
open Communication
open scoped NNReal
noncomputable section

def mix {d : ℕ} {I : Type} [Fintype I] (v : I → Vec d) (x : I → ℝ) : Vec d :=
  fun a => ∑ j, x j * v j a

theorem mix_map {a b : ℕ} {I : Type} [Fintype I] (A : Mat a b) (v : I → Vec b) (x : I → ℝ) :
    A.mulVec (mix v x) = mix (fun j => A.mulVec (v j)) x := by
  funext k
  unfold mix Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dot_mix {d : ℕ} {I : Type} [Fintype I] (u : Vec d) (v : I → Vec d) (x : I → ℝ) :
    dot u (mix v x) = ∑ j, x j * dot u (v j) := by
  exact congrFun (mix_map (a:=1) (fun _ => u) v x) 0

def act {d : ℕ} (a : AttentionHead d) (u v : Vec d) := dot (a.key.mulVec u) (a.query.mulVec v)

theorem score_expansion {I : Type} [Fintype I] {d : ℕ} (a : AttentionHead d)
    (u v : Vec d) (D : I → Vec d) (x y : I → ℝ) :
    act a (u + mix D x) (v + mix D y) =
      act a u v + (∑ j, y j * act a u (D j)) + (∑ j, x j * act a (D j) v) +
      ∑ i, x i * ∑ j, y j * act a (D i) (D j) := by
  have addL (s t z : Vec d) : dot (s+t) z = dot s z + dot t z :=
    add_dotProduct s t z
  have addR (s t z : Vec d) : dot s (t+z) = dot s t + dot s z :=
    dotProduct_add s t z
  have left (E : I → Vec d) (x : I → ℝ) (s : Vec d) :
      dot (mix E x) s = ∑ i, x i * dot (E i) s := by
    change mix E x ⬝ᵥ s = _
    rw [dotProduct_comm]
    exact (dot_mix s E x).trans (Finset.sum_congr rfl (fun i _ => congrArg (x i * ·) (dotProduct_comm _ _)))
  simp only [act, Matrix.mulVec_add, mix_map, addL, addR, left, dot_mix, add_assoc]

/-- At each layer the dictionary keeps the incoming columns, adds all value
images of incoming columns and positions, and adds the MLP output columns. -/
abbrev AttIndex (I P : Type) (H : ℕ) := I ⊕ Fin H × (P ⊕ I)
abbrev NextIndex (I P : Type) (H m : ℕ) := AttIndex I P H ⊕ Fin m

variable {d H : ℕ} {P I σ : Type} [Fintype P] [Fintype I]
variable (L : Layer d H) (p : P → Vec d) (D : I → Vec d)

def attDict : AttIndex I P H → Vec d :=
  Sum.elim D fun hi => (L.heads hi.1).value.mulVec (Sum.elim p D hi.2)

def nextDict : NextIndex I P H L.hidden → Vec d :=
  Sum.elim (attDict L p D) (fun j a => L.B a j)

def stream (x : P → I → ℝ) (i : P) := p i + mix D (x i)

def attCoeff (c : Context σ P) (x : P → I → ℝ) (i : P) : AttIndex I P H → ℝ :=
  let wt h := c.weights (L.heads h).spec.precision (L.score c (stream p D x) h) i
  Sum.elim (x i) fun hi => Sum.elim
    (fun j => (wt hi.1 j : ℝ) / ∑ t, (wt hi.1 t : ℝ))
    (fun a => average (wt hi.1) (fun j => x j a)) hi.2

theorem average_expansion (w : P → ℝ≥0) (x : P → I → ℝ) (v : P → ℝ) (u : I → ℝ) :
    average w (fun j => v j + ∑ a, x j a * u a) =
      (∑ j, ((w j : ℝ) / ∑ t, (w t : ℝ)) * v j) +
      ∑ a, average w (fun j => x j a) * u a := by
  unfold average
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => by ring)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem resid (c : Context σ P) (x : P → I → ℝ) :
    L.resid c (stream p D x) = stream p (attDict L p D) (attCoeff L p D c x) := by
  funext i a
  unfold Layer.resid
  have hv (h : Fin H) (j : P) : (L.heads h).value.mulVec (stream p D x j) a =
      (L.heads h).value.mulVec (p j) a + ∑ b, x j b * (L.heads h).value.mulVec (D b) a := by
    simp [stream, Matrix.mulVec_add, mix_map, mix]
  simp_rw [hv]
  simp only [average_expansion, stream, mix, attDict, attCoeff, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, add_assoc]

def hidden (c : Context σ P) (x : P → I → ℝ) (i : P) (j : Fin L.hidden) : ℝ :=
  match L.activation j with
  | .relu => max 0 (L.gate c (stream p D x) i j)
  | .step => if 0 < L.gate c (stream p D x) i j then 1 else 0

def nextCoeff (c : Context σ P) (x : P → I → ℝ) (i : P) : NextIndex I P H L.hidden → ℝ :=
  Sum.elim (attCoeff L p D c x i) (hidden L p D c x i)

theorem next (c : Context σ P) (x : P → I → ℝ) :
    L.next c (stream p D x) = stream p (nextDict L p D) (nextCoeff L p D c x) := by
  funext i a
  unfold Layer.next
  rw [resid]
  simp only [stream, mix, nextDict, nextCoeff, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, dot, hidden]
  rw [add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end
end Huang.Replay

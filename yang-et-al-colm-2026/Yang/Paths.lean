import Yang.Graph
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option linter.unusedSectionVars false

namespace Yang
variable {Q A : Type} [Fintype Q] [LinearOrder Q] [Fintype A]
variable (δ : Q → A → Q) (weight : Q → A → ℤ)

def cost (q : Q) := total (walk δ q) weight

theorem cost_append (q : Q) (v w : List A) :
    cost δ weight q (v ++ w) = cost δ weight q w + cost δ weight (walk δ q w) v := by
  induction v with
  | nil => simp [cost, total]
  | cons a v ih =>
    change cost δ weight q (v ++ w) + weight (walk δ q (v ++ w)) a = _ + (_ + _)
    rw [ih, walk_append, add_assoc]
    rfl

/-- If all return paths have weight zero, the cost of reaching a state is independent
of the path, since either candidate path can be followed by the same return path. -/
theorem potential_of_loops (root : Q)
    (loops : ∀ w, walk δ root w = root → cost δ weight root w = 0) :
    ∃ V : Vec Q, (∀ w, Inside δ (component δ root) root w →
        cost δ weight root w = V (walk δ root w)) ∧
      ∀ p ∈ component δ root, ∀ a, δ p a ∈ component δ root →
        V (δ p a) - V p = weight p a := by
  classical
  let V (p : Q) := if h : Reach δ root p then cost δ weight root h.choose else 0
  have path (w : List A) (back : Reach δ (walk δ root w) root) :
      cost δ weight root w = V (walk δ root w) := by
    let p := walk δ root w
    have hr : Reach δ root p := ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := back
    have hw' : walk δ root hr.choose = p := hr.choose_spec
    have h₁ := loops (v ++ w) (by rwa [walk_append])
    have h₂ := loops (v ++ hr.choose) (by rwa [walk_append, hw'])
    rw [cost_append] at h₁ h₂
    rw [hw'] at h₂
    change cost δ weight root w = V p
    rw [show V p = _ from dif_pos hr]
    change cost δ weight root w + cost δ weight p v = 0 at h₁
    omega
  refine ⟨V, fun w hw => path w ((mem_component ..).1 (Inside.last δ hw)).2, ?_⟩
  intro p hp a ha
  obtain ⟨⟨w, rfl⟩, back⟩ := (mem_component ..).1 hp
  have h := path (a :: w) ((mem_component ..).1 ha).2
  change cost δ weight root w + weight (walk δ root w) a = V (δ (walk δ root w) a) at h
  rw [path w back] at h
  omega

private def copies (v : List A) : ℕ → List A
  | 0 => []
  | n+1 => v ++ copies v n

theorem large_loop {root : Q} {v : List A} (h : walk δ root v = root)
    (drift : cost δ weight root v ≠ 0) (K : ℕ) :
    ∃ z, walk δ root z = root ∧ (2 * (K : ℤ) < cost δ weight root z ∨
      cost δ weight root z < -(2 * (K : ℤ))) := by
  have pump (n : ℕ) : walk δ root (copies v n) = root ∧
      cost δ weight root (copies v n) = (n : ℤ) * cost δ weight root v := by
    induction n with
    | zero => simp [copies, walk, cost, total]
    | succ n ih =>
      simp only [copies, walk_append, cost_append, ih.1, ih.2, h, Nat.cast_succ, add_mul, one_mul, and_self, true_and]
  let n := 2*K+1
  refine ⟨_, (pump n).1, ?_⟩
  rw [(pump n).2]
  have hn : (n : ℤ) = 2*(K:ℤ)+1 := by simp [n]
  have hn' : 0 < (n : ℤ) := by omega
  cases lt_or_gt_of_ne drift with
  | inl hl =>
    right
    have := mul_le_mul_of_nonneg_left (show cost δ weight root v ≤ -1 by omega) hn'.le
    omega
  | inr hl =>
    left
    have := mul_le_mul_of_nonneg_left (show 1 ≤ cost δ weight root v by omega) hn'.le
    omega

theorem cost_bound (n : ℕ) : ∃ K : ℕ, ∀ q (w : List A), w.length ≤ n →
    -(K : ℤ) ≤ cost δ weight q w ∧ cost δ weight q w ≤ K := by
  let M := ∑ x : Q × A, (weight x.1 x.2).natAbs
  have hm (q : Q) (a : A) : (weight q a).natAbs ≤ M :=
    Finset.single_le_sum (f := fun x : Q × A => (weight x.1 x.2).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (q, a))
  refine ⟨n*M, ?_⟩
  intro q w hw
  have H (v : List A) : -(↑(v.length*M) : ℤ) ≤ cost δ weight q v ∧
      cost δ weight q v ≤ ↑(v.length*M) := by
    induction v with
    | nil => simp [cost, total]
    | cons a v ih =>
      have bound := hm (walk δ q v) a
      have hh := Int.natCast_natAbs (weight (walk δ q v) a)
      have lo := neg_abs_le (weight (walk δ q v) a)
      have hi := le_abs_self (weight (walk δ q v) a)
      change _ ≤ cost δ weight q v + _ ∧ cost δ weight q v + _ ≤ _
      simp only [List.length_cons, Nat.succ_mul, Nat.cast_add]
      omega
  have := Nat.mul_le_mul_right M hw
  have := H w
  omega

end Yang

import Huang.CRASP

namespace Huang.CRASP
noncomputable section

abbrev Stream (σ : Type) := (ℕ → σ) → ℕ → ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def live (i : ℕ) : Bool := decide (i ≠ 0)
def token {σ} (w : ℕ → σ) (i : ℕ) : Option σ := if i = 0 then none else some (w i)

inductive Gate where | linear | relu | step
def Gate.apply : Gate → ℝ → ℝ
  | .linear, z => z
  | .relu, z => max 0 z
  | .step, z => if 0 < z then 1 else 0

inductive Op (σ : Type) (n : ℕ) where
  | input (f : Option σ → Bool)
  | phase (p : Unary)
  | gate (g : Gate) (a b k : ℤ) (x y : Fin n)
  | mean (x : Fin n)
  | prev (x : Fin n)

def Op.out {σ n} (src : Fin n → Stream σ) : Op σ n → Stream σ
  | .input f, w, i => bit (f (token w i))
  | .phase φ, _, i => bit (φ.test i)
  | .gate g a b k x y, w, i => g.apply (a * src x w i + b * src y w i + k)
  | .mean x, w, i => (∑ j ∈ Finset.range (i+1), src x w j) / (i+1)
  | .prev x, w, i => src x w (i-1)

/-- A step carries an all-length certificate for its preactivation. -/
def Op.OK {σ n} (np : Prop) (src : Fin n → Stream σ) : Op σ n → Prop
  | .phase _ | .prev _ => ¬ np
  | .gate .step a b k x y => ∀ w (i : ℕ), 1 / (4 * ((i:ℝ)+1)) ≤ |a * src x w i + b * src y w i + k|
  | _ => True

inductive Tape (σ : Type) (np : Prop) : List (Stream σ) → Type where
  | nil : Tape σ np []
  | push {xs} (t : Tape σ np xs) (op : Op σ xs.length) (ok : op.OK np xs.get) :
      Tape σ np (op.out xs.get :: xs)

variable {σ : Type} {np : Prop}

def Builds (np : Prop) (v : Stream σ) : Prop :=
  ∀ xs, Tape σ np xs → ∃ ys : List (Stream σ), Nonempty (Tape σ np (ys ++ xs)) ∧ v ∈ ys ++ xs

private theorem emit {xs : List (Stream σ)} (t : Tape σ np xs) (op : Op σ xs.length) (h : op.OK np xs.get) :
    Nonempty (Tape σ np (op.out xs.get :: xs)) := ⟨t.push op h⟩

theorem builds_input (f : Option σ → Bool) : Builds np (fun w i => bit (f (token w i))) := by
  intro xs t
  exact ⟨[_], emit t (.input f) trivial, List.mem_cons_self⟩

theorem builds_phase (φ : Unary) (h : ¬ np) : Builds np (fun (_ : ℕ → σ) i => bit (φ.test i)) := by
  intro xs t
  exact ⟨[_], emit t (.phase φ) h, List.mem_cons_self⟩

private theorem unary {v out : Stream σ} (h : Builds np v)
    (mk : ∀ {n}, Fin n → Op σ n)
    (eq : ∀ {xs : List (Stream σ)} (j : Fin xs.length), xs.get j = v → (mk j).out xs.get = out)
    (ok : ∀ {xs : List (Stream σ)} (j : Fin xs.length), xs.get j = v → (mk j).OK np xs.get) : Builds np out := by
  intro xs t
  obtain ⟨ys,⟨t'⟩,mem⟩ := h _ t
  obtain ⟨j,hj⟩ := List.get_of_mem mem
  exact ⟨_ :: ys, emit t' (mk j) (ok j hj), (eq j hj) ▸ List.mem_cons_self⟩

theorem builds_mean {v : Stream σ} (h : Builds np v) :
    Builds np (fun w i => (∑ j ∈ Finset.range (i+1), v w j) / (i+1)) :=
  unary h Op.mean (fun _ hj => by funext w i; simp only [Op.out,hj]) (fun _ _ => trivial)

theorem builds_prev {v : Stream σ} (h : Builds np v) (hn : ¬ np) :
    Builds np (fun w i => v w (i-1)) :=
  unary h Op.prev (fun _ hj => by funext w i; simp only [Op.out,hj]) (fun _ _ => hn)

theorem builds_gate {x y : Stream σ} (hx : Builds np x) (hy : Builds np y)
    (g : Gate) (a b k : ℤ) (safe : g = .step → ∀ w (i : ℕ),
      1 / (4 * ((i:ℝ)+1)) ≤ |a * x w i + b * y w i + k|) :
    Builds np (fun w i => g.apply (a * x w i + b * y w i + k)) := by
  intro xs t
  obtain ⟨ys,⟨t'⟩,mem⟩ := hx _ t
  obtain ⟨zs,⟨t''⟩,mem'⟩ := hy _ t'
  obtain ⟨i,hi⟩ := List.get_of_mem (List.mem_append_right zs mem)
  obtain ⟨j,hj⟩ := List.get_of_mem mem'
  let op : Op σ (zs ++ (ys ++ xs)).length := .gate g a b k i j
  have ok : op.OK np (zs ++ (ys ++ xs)).get := by
    cases g <;> simp only [op,Op.OK,hi,hj]
    exact safe rfl
  refine ⟨op.out (zs ++ (ys ++ xs)).get :: (zs ++ ys), ?_, ?_⟩
  · simpa only [List.cons_append,List.append_assoc] using emit t'' op ok
  · simp only [List.cons_append, List.mem_cons]
    exact Or.inl (by funext w k; simp only [op,Op.out,hi,hj])

theorem builds_lin {x y : Stream σ} (hx : Builds np x) (hy : Builds np y) (a b k : ℤ) :
    Builds np (fun w i => a * x w i + b * y w i + k) :=
  builds_gate hx hy .linear a b k (by simp)

theorem builds_relu {v : Stream σ} (h : Builds np v) : Builds np (fun w i => max 0 (v w i)) := by
  simpa [Gate.apply] using builds_gate h h .relu 1 0 0 (by simp)

theorem builds_add {x y : Stream σ} (hx : Builds np x) (hy : Builds np y) :
    Builds np (fun w i => x w i + y w i) := by simpa using builds_lin hx hy 1 1 0

theorem builds_sub {x y : Stream σ} (hx : Builds np x) (hy : Builds np y) :
    Builds np (fun w i => x w i - y w i) := by simpa [sub_eq_add_neg] using builds_lin hx hy 1 (-1) 0

end
end Huang.CRASP

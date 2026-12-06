import Huang.Inference

/-! C-RASP uses one-based word positions. Physical index zero is reserved
for SOS. Boolean and integer operations can refer to any earlier term using
Lean's ordinary let bindings. -/
namespace Huang.CRASP

structure Unary where
  period : ℕ+
  test : ℕ → Bool
  periodic : ∀ i, test (i + period.val) = test i

/-- Finite sets of causal lags represent local translation-invariant relations.
The query position is the first argument of the source relation. -/
def lagsOf (ψ : ℕ → ℕ → Bool) (radius : ℕ) : Finset ℕ :=
  (Finset.range (radius + 1)).filter (fun l => ψ (l+1) 1)

theorem mem_lagsOf {ψ : ℕ → ℕ → Bool} {radius i j : ℕ}
    (translate : ∀ a b t, 0 < b → b ≤ a → ψ (a+t) (b+t) = ψ a b)
    (locality : ∀ a b, 0 < b → b + radius < a → ψ a b = false)
    (positive : 0 < j) (hj : j ≤ i) :
    i-j ∈ lagsOf ψ radius ↔ ψ i j = true := by
  have eq := translate (i-j+1) 1 (j-1) (by decide) (by omega)
  rw [show i-j+1+(j-1)=i by omega, show 1+(j-1)=j by omega] at eq
  simp only [lagsOf, Finset.mem_filter, Finset.mem_range, ← eq]
  exact ⟨And.right, fun h => ⟨by
    by_contra! h'
    have off := locality i j positive (by omega)
    simp_all, h⟩⟩

inductive Kind where | bit | count

inductive Term (σ : Type) : Kind → Type where
  | token (a : σ) : Term σ .bit
  | truth : Term σ .bit
  | position (φ : Unary) : Term σ .bit
  | neg (p : Term σ .bit) : Term σ .bit
  | conj (p q : Term σ .bit) : Term σ .bit
  | le (a b : Term σ .count) : Term σ .bit
  | one : Term σ .count
  | add (a b : Term σ .count) : Term σ .count
  | sub (a b : Term σ .count) : Term σ .count
  | cond (p : Term σ .bit) (a b : Term σ .count) : Term σ .count
  | count (p : Term σ .bit) : Term σ .count
  | localCount (lags : Finset ℕ) (p : Term σ .bit) : Term σ .count

abbrev Value : Kind → Type | .bit => Bool | .count => ℤ

/-- SOS contributes zero to every source term. At positive positions,
counts and comparisons have their ordinary integer semantics. -/
def Term.eval {σ : Type} [DecidableEq σ] {s : Kind} (w : ℕ → σ) : Term σ s → ℕ → Value s
  | .token a, i => decide (i ≠ 0 ∧ w i = a)
  | .truth, i => decide (i ≠ 0)
  | .position φ, i => decide (i ≠ 0) && φ.test i
  | .neg p, i => decide (i ≠ 0) && !(p.eval w i)
  | .conj p q, i => p.eval w i && q.eval w i
  | .le a b, i => decide (i ≠ 0 ∧ a.eval w i ≤ b.eval w i)
  | .one, i => if i = 0 then 0 else 1
  | .add a b, i => a.eval w i + b.eval w i
  | .sub a b, i => a.eval w i - b.eval w i
  | .cond p a b, i => if p.eval w i then a.eval w i else b.eval w i
  | .count p, i => ∑ j ∈ Finset.range (i+1), (if p.eval w j then 1 else 0 : ℤ)
  | .localCount lags p, i => ∑ l ∈ lags, (if l < i && p.eval w (i-l) then 1 else 0 : ℤ)

/-- The finite lag implementation counts exactly the word positions satisfying
the original binary relation and the Boolean operand. SOS is excluded. -/
theorem Term.eval_localCount {σ} [DecidableEq σ] (p : Term σ .bit) (w : ℕ → σ)
    (ψ : ℕ → ℕ → Bool) (radius i : ℕ)
    (translate : ∀ a b t, 0 < b → b ≤ a → ψ (a+t) (b+t) = ψ a b)
    (locality : ∀ a b, 0 < b → b+radius < a → ψ a b = false) :
    (localCount (lagsOf ψ radius) p).eval w i =
      ∑ j ∈ Finset.Icc 1 i, (if ψ i j && p.eval w j then 1 else 0 : ℤ) := by
  simp only [Term.eval, Finset.sum_boole, Bool.and_eq_true, decide_eq_true_eq]
  apply congrArg ((↑) : ℕ → ℤ)
  apply Finset.card_bij (fun l _ => i-l)
  · intro l hl
    obtain ⟨lag,lt,hit⟩ := Finset.mem_filter.mp hl
    have eq : i-(i-l)=l := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      (mem_lagsOf translate locality (by omega) (by omega : i-l ≤ i)).mp (by rwa [eq]),hit⟩
  · intro a ha b hb eq
    have := (Finset.mem_filter.mp ha).2.1
    have := (Finset.mem_filter.mp hb).2.1
    omega
  · intro j hj
    obtain ⟨inside,rel,hit⟩ := Finset.mem_filter.mp hj
    obtain ⟨pos,le⟩ := Finset.mem_Icc.mp inside
    have eq : i-(i-j)=j := by omega
    exact ⟨i-j, Finset.mem_filter.mpr ⟨(mem_lagsOf translate locality pos le).mpr rel,
      by omega,by rwa [eq]⟩,eq⟩

def Term.NoPE {σ s} : Term σ s → Prop
  | .position _ | .localCount .. => False
  | .token _ | .truth | .one => True
  | .neg p | .count p => p.NoPE
  | .conj a b | .le a b | .add a b | .sub a b => a.NoPE ∧ b.NoPE
  | .cond p a b => p.NoPE ∧ a.NoPE ∧ b.NoPE

structure Program (σ : Type) where
  output : Term σ .bit
  empty : Bool

def letters {σ} (w : List σ) (fallback : σ) (i : ℕ) : σ := w[i-1]?.getD fallback

def Program.accepts {σ} [DecidableEq σ] (p : Program σ) (w : List σ) : Bool :=
  match w with
  | [] => p.empty
  | a :: xs => p.output.eval (letters (a :: xs) a) (a :: xs).length

end Huang.CRASP

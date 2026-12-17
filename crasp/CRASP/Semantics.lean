import CRASP.Syntax
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Order.Interval.Finset.Nat

/-! Word positions start at one. Position zero is reserved for SOS. -/
namespace CRASP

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

theorem Term.eval_sos {σ : Type} [DecidableEq σ] (p : Term σ .bit) (w : ℕ → σ) : p.eval w 0 = false := by
  have aux {s} (t : Term σ s) : match s,t with
      | .bit,q => q.eval w 0 = false
      | .count,_ => True := by
    induction t <;> simp_all [Term.eval]
  exact aux p

def letters {σ} (w : List σ) (fallback : σ) (i : ℕ) : σ := w[i-1]?.getD fallback

def Program.accepts {σ} [DecidableEq σ] (p : Program σ) (w : List σ) : Bool :=
  match w with
  | [] => p.empty
  | a :: xs => p.output.eval (letters (a :: xs) a) (a :: xs).length

def Program.decision {σ : Type} [DecidableEq σ] (p : Program σ) (w : ℕ → σ) (i : ℕ) :=
  if i=0 then p.empty else p.output.eval w i

def Term.rename {α σ s} (f : α → σ) : Term α s → Term σ s
  | .token a => .token (f a)
  | .truth => .truth
  | .position φ => .position φ
  | .neg p => .neg (p.rename f)
  | .conj p q => .conj (p.rename f) (q.rename f)
  | .le a b => .le (a.rename f) (b.rename f)
  | .one => .one
  | .add a b => .add (a.rename f) (b.rename f)
  | .sub a b => .sub (a.rename f) (b.rename f)
  | .cond p a b => .cond (p.rename f) (a.rename f) (b.rename f)
  | .count p => .count (p.rename f)
  | .localCount l p => .localCount l (p.rename f)

theorem Term.eval_rename {α σ s} [DecidableEq α] [DecidableEq σ] (f : α ↪ σ) (t : Term α s)
    (w : ℕ → α) (i : ℕ) : (t.rename f).eval (f ∘ w) i = t.eval w i := by
  induction t generalizing i <;> simp_all [rename,eval,Function.comp_def,f.injective.eq_iff]

theorem Term.noPE_rename {α σ s} (f : α → σ) (t : Term α s) : (t.rename f).NoPE ↔ t.NoPE := by
  induction t <;> simp_all [rename,NoPE]

def Program.rename {α σ} (f : α → σ) (p : Program α) : Program σ := ⟨p.output.rename f,p.empty⟩

theorem Program.accepts_rename {α σ} [DecidableEq α] [DecidableEq σ] (f : α ↪ σ) (p : Program α) (x : List α) :
    (p.rename f).accepts (x.map f) = p.accepts x := by
  cases x with
  | nil => rfl
  | cons a xs =>
    have eq : letters ((a::xs).map f) (f a) = f ∘ letters (a::xs) a := by
      funext i
      simp only [letters,List.getElem?_map,Function.comp_apply]
      cases (a::xs)[i-1]? <;> rfl
    change (p.output.rename f).eval (letters ((a::xs).map f) (f a)) ((a::xs).map f).length = _
    rw [eq,List.length_map,Term.eval_rename]
    rfl

end CRASP

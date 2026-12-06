import Huang.CRASP

/-! Straight-line syntax for Definition 8. Registers are indexed by the
sorts of the preceding lines. Expanding references into terms preserves the
line-by-line semantics at every position. -/
namespace Huang.CRASP

inductive Ref : List Kind → Kind → Type where
  | here {ks k} : Ref (k :: ks) k
  | older {ks k j} (r : Ref ks k) : Ref (j :: ks) k

inductive Instruction (σ : Type) (ks : List Kind) : Kind → Type where
  | token (a : σ) : Instruction σ ks .bit
  | truth : Instruction σ ks .bit
  | position (φ : Unary) : Instruction σ ks .bit
  | neg (p : Ref ks .bit) : Instruction σ ks .bit
  | conj (p q : Ref ks .bit) : Instruction σ ks .bit
  | le (a b : Ref ks .count) : Instruction σ ks .bit
  | one : Instruction σ ks .count
  | add (a b : Ref ks .count) : Instruction σ ks .count
  | sub (a b : Ref ks .count) : Instruction σ ks .count
  | cond (p : Ref ks .bit) (a b : Ref ks .count) : Instruction σ ks .count
  | count (p : Ref ks .bit) : Instruction σ ks .count
  | localCount (lags : Finset ℕ) (p : Ref ks .bit) : Instruction σ ks .count

def Instruction.expand {σ ks k} (read : ∀ {s}, Ref ks s → Term σ s) :
    Instruction σ ks k → Term σ k
  | .token a => .token a
  | .truth => .truth
  | .position φ => .position φ
  | .neg p => .neg (read p)
  | .conj p q => .conj (read p) (read q)
  | .le a b => .le (read a) (read b)
  | .one => .one
  | .add a b => .add (read a) (read b)
  | .sub a b => .sub (read a) (read b)
  | .cond p a b => .cond (read p) (read a) (read b)
  | .count p => .count (read p)
  | .localCount l p => .localCount l (read p)

def Instruction.eval {σ ks k} [DecidableEq σ] (w : ℕ → σ)
    (read : ∀ {s}, Ref ks s → ℕ → Value s) : Instruction σ ks k → ℕ → Value k
  | .token a, i => decide (i ≠ 0 ∧ w i = a)
  | .truth, i => decide (i ≠ 0)
  | .position φ, i => decide (i ≠ 0) && φ.test i
  | .neg p, i => decide (i ≠ 0) && !(read p i)
  | .conj p q, i => read p i && read q i
  | .le a b, i => decide (i ≠ 0 ∧ read a i ≤ read b i)
  | .one, i => if i=0 then 0 else 1
  | .add a b, i => read a i + read b i
  | .sub a b, i => read a i - read b i
  | .cond p a b, i => if read p i then read a i else read b i
  | .count p, i => ∑ j ∈ Finset.range (i+1), (if read p j then 1 else 0 : ℤ)
  | .localCount lags p, i => ∑ l ∈ lags, (if l < i && read p (i-l) then 1 else 0 : ℤ)

inductive Lines (σ : Type) : List Kind → Type where
  | nil : Lines σ []
  | snoc {ks k} (prev : Lines σ ks) (line : Instruction σ ks k) : Lines σ (k :: ks)

def Lines.expand {σ} : {ks : List Kind} → Lines σ ks → {s : Kind} → Ref ks s → Term σ s
  | _, .snoc prev op, _, .here => op.expand (fun j => prev.expand j)
  | _, .snoc prev _, _, .older j => prev.expand j

def Lines.eval {σ} [DecidableEq σ] (w : ℕ → σ) :
    {ks : List Kind} → Lines σ ks → {s : Kind} → Ref ks s → ℕ → Value s
  | _, .snoc prev op, _, .here => op.eval w (fun j => prev.eval w j)
  | _, .snoc prev _, _, .older j => prev.eval w j

theorem Lines.eval_expand {σ ks} [DecidableEq σ] (ls : Lines σ ks) (w : ℕ → σ) {s} (r : Ref ks s) :
    (ls.expand r).eval w = ls.eval w r := by
  induction ls generalizing s with
  | nil => nomatch r
  | snoc prev op ih =>
    cases r with
    | older j => exact ih j
    | here =>
      funext i
      cases op <;> simp only [Lines.expand,Lines.eval,Instruction.expand,Term.eval,Instruction.eval,ih]

def Instruction.NoPE {σ ks k} : Instruction σ ks k → Prop
  | .position _ | .localCount .. => False
  | _ => True

def Lines.NoPE {σ} : {ks : List Kind} → Lines σ ks → Prop
  | _, .nil => True
  | _, .snoc prev op => prev.NoPE ∧ op.NoPE

theorem Lines.expand_noPE {σ ks} (ls : Lines σ ks) (h : ls.NoPE) {s} (r : Ref ks s) :
    (ls.expand r).NoPE := by
  induction ls generalizing s with
  | nil => nomatch r
  | snoc prev op ih =>
    cases r with
    | older j => exact ih h.1 j
    | here =>
      have allowed := h.2
      have old := @ih h.1
      cases op <;> simp_all [Lines.expand,Instruction.expand,Term.NoPE,Instruction.NoPE]

/-- End a sequence at its designated Boolean output. This also allows
trailing count lines after the last Boolean line. -/
def Program.ofLines {σ ks} (ls : Lines σ ks) (output : Ref ks .bit) (empty : Bool) : Program σ :=
  ⟨ls.expand output, empty⟩

def Lines.accepts {σ ks} [DecidableEq σ] (ls : Lines σ ks) (output : Ref ks .bit)
    (empty : Bool) : Word σ → Bool
  | [] => empty
  | a :: xs => ls.eval (letters (a :: xs) a) output (a :: xs).length

theorem Program.ofLines_accepts {σ ks} [DecidableEq σ] (ls : Lines σ ks) (output : Ref ks .bit)
    (empty : Bool) (x : Word σ) :
    (Program.ofLines ls output empty).accepts x = ls.accepts output empty x := by
  cases x with
  | nil => rfl
  | cons a xs => exact congrFun (ls.eval_expand (letters (a::xs) a) output) _

end Huang.CRASP

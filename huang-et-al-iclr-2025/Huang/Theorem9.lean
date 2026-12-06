import Huang.CRASPLines
import Huang.CRASPCompile
import Huang.CRASPWord

/-! Theorem 9. A periodic, local C-RASP program has a fixed matrix transformer
with integral parameters and all-length attention and decision margins. The
same construction yields zero positional parameters for the NoPE fragment. -/
namespace Huang.CRASP
open Transformer
noncomputable section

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

variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]

def Program.decision (p : Program σ) (w : ℕ → σ) (i : ℕ) :=
  if i=0 then p.empty else p.output.eval w i

omit [Fintype σ] [Nonempty σ] in
private theorem Program.compile (p : Program σ) :
    Builds p.output.NoPE (fun w i => bit (p.decision w i)) := by
  have main := p.output.compile (np:=p.output.NoPE) id
  let f (a : Option σ) := a.isNone && p.empty
  have aux := builds_input (np:=p.output.NoPE) f
  convert builds_add main aux using 1
  funext w i
  by_cases z : i=0
  · subst i
    simp [decision,f,token,Term.eval_sos,bit]
  · simp [decision,z,f,token,bit]

def last (x : Word σ) : Fin (length x) := ⟨x.length, Nat.lt_succ_self _⟩

/-- Compile a program into a single limit transformer recognizing its language,
including its prescribed answer at SOS on the empty word. -/
theorem Program.transformer (p : Program σ) (yes no : σ) (ne : yes ≠ no) :
    ∃ T : Transformer σ, LimitParameters .separate T ∧ (∀ k, T.ValidThrough margins k) ∧
      (p.output.NoPE → (∀ i, T.position i = 0) ∧ ∀ h : T.HeadIndex, ∀ j, (T.atHead h).spec.position j = 0) ∧
      ∀ x : Word σ, T.eval 0 x (last x) = if p.accepts x then yes else no := by
  obtain ⟨ys,⟨t⟩,mem⟩ := p.compile [] .nil
  obtain ⟨out,eq⟩ := List.get_of_mem mem
  refine ⟨t.model out yes no,t.parameters out yes no,t.valid out yes no ne _ eq,t.nope out yes no,?_⟩
  intro x
  cases x with
  | nil => exact t.eval out yes no ne _ eq [] (Classical.arbitrary σ) (last [])
  | cons a xs =>
    simpa [decision,Program.accepts,last] using t.eval out yes no ne _ eq (a::xs) a (last (a::xs))

end
end Huang.CRASP

namespace Huang
open CRASP

/-- Theorem 9 for an input alphabet embedded in the model alphabet, with
distinct decision symbols. All words include the empty word. -/
theorem theorem9 {α σ : Type} [DecidableEq α] [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (input : α ↪ σ) (p : CRASP.Program α) (yes no : σ) (distinct : yes ≠ no) :
    ∃ T : Transformer σ, LimitParameters .separate T ∧ (∀ k, T.ValidThrough CRASP.margins k) ∧
      (p.output.NoPE → (∀ i, T.position i = 0) ∧ ∀ h : T.HeadIndex, ∀ j, (T.atHead h).spec.position j = 0) ∧
      ∀ w : List α, T.eval 0 (w.map input) (CRASP.last (w.map input)) =
        if p.accepts w then yes else no := by
  obtain ⟨T,params,valid,nope,eval⟩ := (p.rename input).transformer yes no distinct
  exact ⟨T,params,valid,fun h => nope ((p.output.noPE_rename _).mpr h),fun w => by
    simpa only [p.accepts_rename] using eval (w.map input)⟩

/-- The same theorem for a sequence of instructions referring to earlier
registers, with acceptance evaluated directly by running those instructions. -/
theorem theorem9_lines {α σ : Type} [DecidableEq α] [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (input : α ↪ σ) {ks} (ls : Lines α ks) (output : Ref ks .bit) (empty : Bool)
    (yes no : σ) (distinct : yes ≠ no) :
    ∃ T : Transformer σ, LimitParameters .separate T ∧ (∀ k, T.ValidThrough CRASP.margins k) ∧
      (ls.NoPE → (∀ i, T.position i = 0) ∧ ∀ h : T.HeadIndex, ∀ j, (T.atHead h).spec.position j = 0) ∧
      ∀ w : List α, T.eval 0 (w.map input) (CRASP.last (w.map input)) =
        if ls.accepts output empty w then yes else no := by
  obtain ⟨T,params,valid,nope,eval⟩ := theorem9 input (Program.ofLines ls output empty) yes no distinct
  exact ⟨T,params,valid,fun h => nope (ls.expand_noPE h output),fun w => by
    simpa only [Program.ofLines_accepts] using eval w⟩

end Huang

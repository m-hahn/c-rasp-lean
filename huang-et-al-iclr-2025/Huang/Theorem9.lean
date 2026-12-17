import Huang.CRASPLines
import Huang.CRASPCompile
import Huang.CRASPWord

/-! Theorem 9. A periodic, local C-RASP program has a fixed matrix transformer
with integral parameters and all-length attention and decision margins. The
same construction yields zero positional parameters for the NoPE fragment. -/
namespace Huang.CRASP
open Transformer
noncomputable section

variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]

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
  obtain ⟨ys,⟨t⟩,mem⟩ := Program.compile p [] .nil
  obtain ⟨out,eq⟩ := List.get_of_mem mem
  refine ⟨t.model out yes no,t.parameters out yes no,t.valid out yes no ne _ eq,t.nope out yes no,?_⟩
  intro x
  cases x with
  | nil => exact t.eval out yes no ne _ eq [] (Classical.arbitrary σ) (last [])
  | cons a xs =>
    simpa [decision,Program.accepts,last] using t.eval out yes no ne _ eq (a::xs) a (last (a::xs))

end
end Huang.CRASP

namespace CRASP.Program
export Huang.CRASP.Program (transformer)
end CRASP.Program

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

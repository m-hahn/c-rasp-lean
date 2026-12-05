import Huang.RoutingActions

namespace Huang.Routing
open Communication
open scoped NNReal
noncomputable section

/-- Eliminate a physical coordinate into the six blocks of the residual
stream. Each branch retains the original index within its block. -/
macro "channel_cases " i:ident " by " solve:tacticSeq : tactic =>
  `(tactic| induction ($i:ident) using Fin.addCases with
    | left $i => $solve
    | right $i =>
      induction ($i:ident) using Fin.addCases with
      | left $i => $solve
      | right $i =>
        induction ($i:ident) using Fin.addCases with
        | left $i => $solve
        | right $i =>
          induction ($i:ident) using Fin.addCases with
          | left $i => $solve
          | right last => fin_cases last <;> ($solve))

variable {σ P : Type} {d D H p : ℕ}

theorem update_main (x : State d D) (v : Vec d) :
    x.pack + (primary (D:=D) v).pack = ({x with main := x.main+v}).pack := by
  funext i; channel_cases i by simp [Channels.pack,primary,Channels.nil]

theorem update_copy (x : State d D) (v : Vec D) :
    x.pack + (copied (d:=d) v).pack = ({x with copy := x.copy+v}).pack := by
  funext i; channel_cases i by simp [Channels.pack,copied,Channels.nil]

theorem update_mark (x : State d D) (v : Vec D) :
    x.pack + (indicator (d:=d) v).pack = ({x with mark := x.mark+v}).pack := by
  funext i; channel_cases i by simp [Channels.pack,indicator,Channels.nil]

theorem update_phase (x : State d D) (v : Vec D) :
    x.pack + (positional (d:=d) v).pack = ({x with phase := x.phase+v}).pack := by
  funext i; channel_cases i by simp [Channels.pack,positional,Channels.nil]

theorem sum_main {n : ℕ} (f : Fin n → Vec d) (i : Fin (width d D)) :
    ∑ a, (primary (D:=D) (f a)).pack i = (primary (D:=D) (fun j => ∑ a, f a j)).pack i := by
  channel_cases i by simp [Channels.pack,primary,Channels.nil]

theorem sum_indicator (z : Fin D → ℝ) (i : Fin (width d D)) :
    ∑ a, z a * (indicator (d:=d) (unitVec a)).pack i = (indicator (d:=d) z).pack i := by
  channel_cases i by simp [Channels.pack,indicator,Channels.nil,unitVec,Pi.single_apply,mul_ite]

theorem average_main [Fintype P] (wt : P → ℝ≥0) (v : P → Vec d) (i : Fin (width d D)) :
    average wt (fun j => (primary (D:=D) (v j)).pack i) = (primary (D:=D) (fun a => average wt (fun j => v j a))).pack i := by
  channel_cases i by simp [Channels.pack,primary,Channels.nil,average]

theorem average_const [Fintype P] (wt : P → ℝ≥0) (z : ℝ) :
    average wt (fun _ => z) = average wt (fun _ => 1) * z := by
  simp only [average,mul_one,← Finset.sum_mul]
  ring

structure Start (c : Context σ P) where
  first : P
  zero : c.index first = 0
  injective : Function.Injective c.index
  inside : ∀ i, c.index i < c.size
  sos : ∀ i, c.token i = none ↔ c.index i = 0

def Start.ofSplit {l r : ℕ} {a : Fin l → Option σ} {b : Fin r → Option σ}
    (sz : 0 < l+r) (ok : ValidSplit a b) : Start (Context.split a b) := by
  have hp : ∃ i : Fin l ⊕ Fin r, (Context.split a b).index i = 0 := by
    by_cases h : 0 < l
    · exact ⟨Sum.inl ⟨0,h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨0,by omega⟩,show l+0 = 0 by omega⟩
  refine ⟨hp.choose,hp.choose_spec,?_,?_,?_⟩
  · intro i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [Context.split_index,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,Nat.add_left_cancel_iff] <;>
      first | exact Fin.ext | (have := i.isLt; have := j.isLt; omega)
  · rintro (i|i) <;> simp only [Context.split_size,Context.split_index,Sum.elim_inl,Sum.elim_inr] <;> have := i.isLt <;> omega
  · rintro (i|i)
    · exact ok.1 i
    · exact ok.2 i

def Start.bit {c : Context σ P} (_s : Start c) (i : P) : ℝ := if c.index i = 0 then 1 else 0

theorem Start.at_zero {c : Context σ P} (s : Start c) (j : P) : c.index j = 0 ↔ j = s.first :=
  ⟨fun h => s.injective (h.trans s.zero.symm),fun h => h ▸ s.zero⟩

theorem Start.bit_token {c : Context σ P} (s : Start c) (i : P) :
    s.bit i = if (c.token i).isNone then 1 else 0 := by simp [Start.bit,s.sos i]

end
end Huang.Routing

import Huang.CRASPCircuit

namespace Huang.CRASP
noncomputable section
variable {σ : Type} {np : Prop}

def normalized (z : ℤ) (i : ℕ) : ℝ := (z : ℝ) / (i+1)

def Term.bound {s} : Term σ s → ℕ
  | .cond _ a b => max a.bound b.bound
  | .add a b | .sub a b => a.bound + b.bound
  | .localCount lags _ => lags.card
  | _ => 1

private theorem units_bound {ι : Type} (s : Finset ι) (p : ι → Bool) :
    |(∑ j ∈ s, (if p j then 1 else 0 : ℤ) : ℤ)| ≤ (s.card : ℤ) := by
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num))]
  calc
    _ ≤ ∑ _ ∈ s, (1:ℤ) := Finset.sum_le_sum (fun j _ => by cases p j <;> decide)
    _ = _ := by simp

variable [DecidableEq σ]

theorem Term.eval_bound {s} (t : Term σ s) (w : ℕ → σ) (i : ℕ) :
    match s, t with
    | .bit, _ => True
    | .count, t => |t.eval w i| ≤ (t.bound : ℤ) * (i+1) := by
  induction t <;> try trivial
  case one => simp [eval,bound]; split <;> simp_all
  case add a b ha hb =>
    exact (abs_add_le ..).trans (by simpa [bound,add_mul] using add_le_add ha hb)
  case sub a b ha hb =>
    exact (abs_sub ..).trans (by simpa [bound,add_mul] using add_le_add ha hb)
  case cond p a b _ ha hb =>
    simp only [eval,bound]
    split
    · exact ha.trans (by gcongr; exact le_max_left ..)
    · exact hb.trans (by gcongr; exact le_max_right ..)
  case count p _ => simpa [eval,bound] using units_bound (Finset.range (i+1)) (p.eval w)
  case localCount l p _ =>
    apply (units_bound l (fun d => decide (d < i) && p.eval w (i-d))).trans
    simp only [bound]
    nlinarith [Nat.cast_nonneg (α:=ℤ) l.card, Nat.cast_nonneg (α:=ℤ) i]

private theorem bounded (t : Term σ .count) (w : ℕ → σ) (i : ℕ) :
    |normalized (t.eval w i) i| ≤ t.bound := by
  rw [normalized,abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)+1), div_le_iff₀ (by positivity)]
  exact_mod_cast t.eval_bound w i

theorem Term.eval_sos (p : Term σ .bit) (w : ℕ → σ) : p.eval w 0 = false := by
  have aux {s} (t : Term σ s) : match s,t with
      | .bit,q => q.eval w 0 = false
      | .count,_ => True := by
    induction t <;> simp_all [Term.eval]
  exact aux p

section
omit [DecidableEq σ]

def unit (i : ℕ) : ℝ := 1 / (i+1)

private theorem live_wire : Builds np (fun (_ : ℕ → σ) i => bit (live i)) := by
  convert builds_input (σ:=σ) (np:=np) Option.isSome using 1
  funext w i
  by_cases h : i = 0 <;> simp [token,live,h]

private theorem sos_wire : Builds np (fun (_ : ℕ → σ) i => bit (decide (i = 0))) := by
  convert builds_input (σ:=σ) (np:=np) Option.isNone using 1
  funext w i
  by_cases h : i = 0 <;> simp [token,h]

private theorem unit_wire : Builds np (fun (_ : ℕ → σ) i => unit i) := by
  convert builds_mean (sos_wire (σ:=σ) (np:=np)) using 1
  funext w i
  simp [unit,bit]

private theorem and_wire {a b : (ℕ → σ) → ℕ → Bool}
    (ha : Builds np (fun w i => bit (a w i))) (hb : Builds np (fun w i => bit (b w i))) :
    Builds np (fun w i => bit (a w i && b w i)) := by
  convert builds_gate ha hb .relu 1 1 (-1) (by simp) using 1
  funext w i
  cases a w i <;> cases b w i <;> norm_num [bit,Gate.apply]

/-- Mask a signed, bounded real stream with a bit using two ReLUs. -/
private theorem mask {p : (ℕ → σ) → ℕ → Bool} {v : Stream σ} (B : ℕ)
    (hp : Builds np (fun w i => bit (p w i))) (hv : Builds np v) (bound : ∀ w i, |v w i| ≤ B) :
    Builds np (fun w i => if p w i then v w i else 0) := by
  have pos := builds_gate hv hp .relu 1 B (-(B:ℤ)) (by simp)
  have neg := builds_gate hv hp .relu (-1) B (-(B:ℤ)) (by simp)
  convert builds_sub pos neg using 1
  funext w i
  have h := abs_le.mp (bound w i)
  cases eq : p w i <;> simp [Gate.apply,bit]
  · rw [max_eq_left (by linarith : v w i + -(B:ℝ) ≤ 0),
        max_eq_left (by linarith : -(v w i) + -(B:ℝ) ≤ 0)]
    ring
  · rcases le_total 0 (v w i) with h|h <;> simp [max_eq_left,max_eq_right,h,neg_nonpos,neg_nonneg]

private theorem unit_bound (i : ℕ) : |unit i| ≤ 1 := by
  rw [unit,abs_of_pos (by positivity),div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) i]

private theorem shift_wire {v : Stream σ} (h : Builds np v) (hn : ¬ np) (l : ℕ) :
    Builds np (fun w i => v w (i-l)) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    convert builds_prev ih hn using 1
    funext w i
    congr 1
    omega

private theorem sum_wire {ι : Type} (s : Finset ι) (v : ι → Stream σ)
    (h : ∀ a ∈ s, Builds np (v a)) : Builds np (fun w i => ∑ a ∈ s, v a w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [bit] using builds_input (σ:=σ) (np:=np) (fun _ => false)
  | insert a s ha ih =>
    simpa [Finset.sum_insert,ha] using builds_add (h a (by simp))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

private theorem comparison {a b : (ℕ → σ) → ℕ → ℤ}
    (ha : Builds np (fun w i => normalized (a w i) i))
    (hb : Builds np (fun w i => normalized (b w i) i)) :
    Builds np (fun w i => bit (decide (a w i ≤ b w i))) := by
  let d : Stream σ := fun w i => normalized (b w i) i - normalized (a w i) i
  have hd : Builds np d := builds_sub hb ha
  have eq (w i) : 2 * d w i + unit i = ((2*(b w i-a w i)+1 : ℤ) : ℝ) / (i+1) := by
    simp [d,normalized,unit,div_eq_mul_inv]; ring
  have gap (w i) : (1:ℝ) ≤ |((2*(b w i-a w i)+1:ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : 2*(b w i-a w i)+1 ≠ 0)
  have gate := builds_gate hd (unit_wire (σ:=σ) (np:=np)) .step 2 1 0 (by
    intro _ w i
    norm_num only [Int.cast_ofNat,Int.cast_one,Int.cast_zero,one_mul,add_zero]
    rw [eq,abs_div,abs_of_pos (by positivity : 0<(i:ℝ)+1)]
    calc 1 / (4*((i:ℝ)+1)) ≤ 1 / (i+1) := by gcongr; linarith
         _ ≤ _ := by gcongr; exact gap w i)
  convert gate using 1
  funext w i
  simp only [Gate.apply,Int.cast_ofNat,Int.cast_one,Int.cast_zero,one_mul,add_zero,eq,
    div_pos_iff_of_pos_right (by positivity : 0 < (i:ℝ)+1),bit,Bool.decide_eq_true,Int.cast_pos]
  by_cases h : a w i ≤ b w i
  · simp [h,show 0 < 2*(b w i-a w i)+1 by omega]
  · simp [h,show ¬ 0 < 2*(b w i-a w i)+1 by omega]

end

/-- Each source operation compiles to a finite circuit. Its count wire holds
the signed integer divided by the physical prefix length. -/
theorem Term.compile {s} (t : Term σ s) (hn : np → t.NoPE) :
    match s, t with
    | .bit, t => Builds np (fun w i => bit (t.eval w i))
    | .count, t => Builds np (fun w i => normalized (t.eval w i) i) := by
  induction t with
  | token a =>
    convert builds_input (σ:=σ) (np:=np) (fun x => decide (x = some a)) using 1
    funext w i
    by_cases h : i=0 <;> simp [eval,CRASP.token,h]
  | truth => exact live_wire
  | position φ => exact and_wire live_wire (builds_phase φ hn)
  | neg p ih =>
    have hp := ih hn
    have complement := builds_lin hp hp (-1) 0 1
    have h : Builds np (fun w i => bit (!(p.eval w i))) := by
      convert complement using 1
      funext w i
      cases p.eval w i <;> norm_num [bit]
    exact and_wire live_wire h
  | conj p q hp hq => exact and_wire (hp (fun h => (hn h).1)) (hq (fun h => (hn h).2))
  | le a b ha hb =>
    have h := and_wire (live_wire (σ:=σ) (np:=np)) (comparison (ha (fun h => (hn h).1)) (hb (fun h => (hn h).2)))
    simpa [eval,live, Bool.decide_and] using h
  | one =>
    convert mask 1 (live_wire (σ:=σ) (np:=np)) unit_wire (fun _ i => by simpa using unit_bound i) using 1
    funext w i
    by_cases h : i=0 <;> simp [eval,normalized,live,unit,h]
  | add a b ha hb =>
    simpa [eval,normalized,add_div] using builds_add (ha (fun h => (hn h).1)) (hb (fun h => (hn h).2))
  | sub a b ha hb =>
    simpa [eval,normalized,sub_div] using builds_sub (ha (fun h => (hn h).1)) (hb (fun h => (hn h).2))
  | cond p a b hp ha hb =>
    have pos := hp (fun h => (hn h).1)
    have neg : Builds np (fun w i => bit (!(p.eval w i))) := by
      convert builds_lin pos pos (-1) 0 1 using 1
      funext w i; cases p.eval w i <;> norm_num [bit]
    have x := mask a.bound pos (ha (fun h => (hn h).2.1)) (bounded a)
    have y := mask b.bound neg (hb (fun h => (hn h).2.2)) (bounded b)
    convert builds_add x y using 1
    funext w i; cases h : p.eval w i <;> simp [eval,h]
  | count p hp =>
    convert builds_mean (hp hn) using 1
    funext w i
    simp [eval,normalized,bit]
  | localCount lags p hp =>
    have off : ¬ np := hn
    have child := hp (fun h => (off h).elim)
    let v (l : ℕ) : Stream σ := fun w i => if p.eval w (i-l) then unit i else 0
    have make (l) : Builds np (v l) := mask 1 (shift_wire child off l) unit_wire (fun _ i => by simpa using unit_bound i)
    convert sum_wire lags v (fun l _ => make l) using 1
    funext w i
    simp only [eval,normalized,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : l < i
    · cases e : p.eval w (i-l) <;> simp [h,e,v,unit]
    · simp [h,v,Nat.sub_eq_zero_of_le (by omega : i ≤ l),Term.eval_sos]

end
end Huang.CRASP

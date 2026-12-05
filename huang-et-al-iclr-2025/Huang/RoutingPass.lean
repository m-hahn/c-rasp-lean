import Huang.RoutingState

namespace Huang.Routing
open Communication Transformer
open scoped NNReal
noncomputable section

variable {σ P : Type} [Fintype P] {d D H : ℕ}

def logits (a : AttentionHead d) (c : Context σ P) (s : P → Vec d) (i j : P) :=
  bilinear a (s j) (s i) + a.spec.position (c.index i-c.index j)

def output (a : AttentionHead d) (c : Context σ P) (s : P → Vec d) (i : P) (b : Fin d) :=
  average (c.weights a.spec.precision (logits a c s) i) (fun j => a.value.mulVec (s j) b)

theorem silent_out (p : ℕ) (c : Context σ P) (s : P → Vec d) (i : P) (b : Fin d) :
    output (silent d p) c s i b = 0 := by simp [output,silent,average]

def base (T : Transformer σ) (c : Context σ P) (o D : ℕ) (hd : 0 < D) (s : Start c) (i : P) : State T.width D :=
  ⟨T.embed (c.token i) + (if c.index i = 0 then T.position 0 else 0),phaseAt D hd (o+c.index i),0,0,s.bit i,1⟩

def broadcast (T : Transformer σ) (c : Context σ P) (o D : ℕ) (hd : 0 < D) (s : Start c) (i : P) : State T.width D :=
  { base T c o D hd s i with copy := phaseAt D hd o }

variable (T : Transformer σ) (c : Context σ P) (o D p : ℕ) (hd : 0 < D) (s : Start c)

omit [Fintype P] in
theorem initial_core : initial c o (core T D p hd) = fun i => (base T c o D hd s i).pack := by
  funext i
  change (token _ _).pack + (positional _).pack = _
  rw [update_phase]
  by_cases z : c.index i = 0
  · have eq := (s.sos i).mpr z
    simp [core,base,token,Channels.nil,Start.bit,z,eq]
  · have eq : c.token i ≠ none := fun h => z ((s.sos i).mp h)
    cases ht : c.token i <;> simp_all [core,base,token,Channels.nil,Start.bit]

omit [Fintype P] in
theorem first_rule (i j : P) :
    logits (firstHead T.width D p) c (fun j => (base T c o D hd s j).pack) i j =
      if c.index j = 0 then 0 else -magnitude p := by
  classical
  rw [logits,first_score]
  change ((if c.index j = 0 then 1 else 0)-1)*magnitude p*1+0 = _
  split <;> ring

theorem first_output (i : P) (b : Fin (width T.width D)) :
    output (firstHead T.width D p) c (fun j => (base T c o D hd s j).pack) i b =
      (copied (d:=T.width) (phaseAt D hd o)).pack b := by
  classical
  have eq : c.weights p (logits (firstHead T.width D p) c (fun j => (base T c o D hd s j).pack)) i =
      fun j => if j = s.first then ((2^p : ℕ) : ℝ≥0) else 0 := by
    funext j
    rw [Context.weights,first_rule]
    simp only [s.at_zero j]
    by_cases hj : j = s.first
    · simp [hj,s.zero,zero_weight]
    · have hp := s.inside j
      have ne := (s.at_zero j).not.mpr hj
      simp [hj,off_weight p (show 2 ≤ c.size by omega)]
  unfold output
  rw [show (firstHead T.width D p).spec.precision = p from rfl,eq,average_single _ _ (by positivity),first_value]
  simp [base,s.zero]

theorem first_next :
    (firstLayer T.width D H p).next c (fun j => (base T c o D hd s j).pack) =
    fun i => (broadcast T c o D hd s i).pack := by
  let root : Fin (D+H) := ⟨0,by omega⟩
  have mr (i : P) (b : Fin (width T.width D)) :
      (firstLayer T.width D H p).resid c (fun j => (base T c o D hd s j).pack) i b =
        (broadcast T c o D hd s i).pack b := by
    change (base T c o D hd s i).pack b + (∑ h, output ((firstLayer T.width D H p).heads h) c _ i b) = _
    rw [Finset.sum_eq_single root]
    · rw [show (firstLayer T.width D H p).heads root = firstHead T.width D p from by simp [firstLayer,root],first_output]
      exact congrFun (update_copy (base T c o D hd s i) (phaseAt D hd o)) b |>.trans
        (by simp [base,broadcast])
    · intro h _ ne
      have nz : h.val ≠ 0 := fun h0 => ne (Fin.ext h0)
      rw [show (firstLayer T.width D H p).heads h = silent _ p from if_neg nz,silent_out]
    · simp
  funext i b
  unfold Layer.next
  rw [mr]
  simp [firstLayer,dot]

def picked {c : Context σ P} (D : ℕ) (i : P) (a : Fin D) : ℝ :=
  if c.size = 1 ∨ a.val = c.index i%D then 1 else 0

omit [Fintype P] in
theorem second_rule (a : Fin D) (i j : P) :
    logits (secondHead T.width p a) c (fun j => (broadcast T c o D hd s j).pack) i j =
      if a.val = c.index i%D then 0 else -magnitude p := by
  rw [logits,second_score]
  change magnitude p * (dot (phaseAt D hd o) (fun u => phaseAt D hd (o+c.index i) (rotate a u)) - 1*1)+0 = _
  rw [phase_match]
  split <;> ring

theorem second_output (a : Fin D) (i : P) (b : Fin (width T.width D)) :
    output (secondHead T.width p a) c (fun j => (broadcast T c o D hd s j).pack) i b =
      picked (c:=c) D i a * (indicator (d:=T.width) (unitVec a)).pack b := by
  let wt := c.weights p (logits (secondHead T.width p a) c (fun j => (broadcast T c o D hd s j).pack)) i
  have scalar : average wt (fun _ => 1) = picked (c:=c) D i a := by
    unfold picked
    split
    · rename_i h
      apply average_one _ i
      change (if c.index i ≤ c.index i then expWeight p _ _ else 0) ≠ 0
      rw [if_pos le_rfl, second_rule]
      rcases h with sz|phase
      · rw [sz,one_weight]; positivity
      · rw [if_pos phase,zero_weight]; positivity
    · rename_i h
      have sz : 2 ≤ c.size := by have := s.inside i; omega
      have neq : a.val ≠ c.index i%D := fun q => h (Or.inr q)
      have none : wt = fun _ => 0 := by funext j; simp [wt,Context.weights,second_rule,neq,off_weight p sz]
      rw [none,average_zero]
  have val (j : P) : (secondHead T.width p a).value.mulVec (broadcast T c o D hd s j).pack =
      (indicator (d:=T.width) (unitVec a)).pack := by
    rw [second_value]
    apply congrArg (fun v => (indicator (d:=T.width) v).pack)
    funext h
    simp [broadcast,base,unitVec,Pi.single_apply]
  change average wt _ = _
  simp_rw [val]
  rw [average_const,scalar]

def marked (T : Transformer σ) (c : Context σ P) (o D : ℕ) (hd : 0 < D) (s : Start c) (i : P) : State T.width D :=
  { broadcast T c o D hd s i with mark := picked (c:=c) D i }

theorem second_resid :
    (secondLayer T.width H p (fun a : Fin D => T.position a.val)).resid c (fun j => (broadcast T c o D hd s j).pack) =
      fun i => (marked T c o D hd s i).pack := by
  funext i b
  change (broadcast T c o D hd s i).pack b + (∑ h, output ((secondLayer T.width H p _).heads h) c _ i b) = _
  rw [Fin.sum_univ_add]
  simp only [secondLayer,Fin.append_left,Fin.append_right,silent_out,Finset.sum_const_zero,add_zero,second_output,sum_indicator]
  exact (congrFun (update_mark (broadcast T c o D hd s i) (picked (c:=c) D i)) b).trans (by simp [marked,broadcast,base])

end
end Huang.Routing

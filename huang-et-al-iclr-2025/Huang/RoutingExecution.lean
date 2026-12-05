import Huang.RoutingPass

namespace Huang.Routing
open Communication Transformer
noncomputable section

variable {σ P : Type} [Fintype P] (T : Transformer σ) (c : Context σ P) (o D p : ℕ) (hd : 0 < D) (s : Start c)
variable {H : ℕ}

theorem second_gate (i : P) (a : Fin D) : (secondLayer T.width H p (fun u : Fin D => T.position u.val)).gate c
    (fun j => (broadcast T c o D hd s j).pack) i a = picked (c:=c) D i a - s.bit i := by
  unfold Layer.gate
  rw [second_resid T c o D p hd s]
  change 0+dot (Channels.pack _) (marked T c o D hd s i).pack = _
  rw [Channels.dot_pack]
  simp [secondLayer,Channels.nil,marked,broadcast,base,unit_dot,sub_eq_add_neg]

omit [Fintype P] in
theorem gate_relu (i : P) (a : Fin D) :
    max 0 (picked (c:=c) D i a - s.bit i) =
    if c.index i = 0 then 0 else if a.val = c.index i%D then 1 else 0 := by
  have bound := s.inside i
  by_cases z : c.index i = 0
  · simp [picked,Start.bit,z]; split <;> norm_num
  · have size : c.size ≠ 1 := by omega
    by_cases test : a.val = c.index i%D <;> simp [picked,Start.bit,z,size,test]

def ready (T : Transformer σ) (c : Context σ P) (o D : ℕ) (hd : 0 < D) (s : Start c) (i : P) : State T.width D :=
  { marked T c o D hd s i with main := initial c 0 T i }

theorem second_next (period : ∀ i, T.position (i%D) = T.position i) :
    (secondLayer T.width H p (fun u : Fin D => T.position u.val)).next c (fun j => (broadcast T c o D hd s j).pack) =
    fun i => (ready T c o D hd s i).pack := by
  let L := secondLayer T.width H p (fun u : Fin D => T.position u.val)
  funext i
  let z (a : Fin D) : ℝ := if c.index i = 0 then 0 else if a.val = c.index i%D then 1 else 0
  have acts : (fun a => match L.activation a with
        | .relu => max 0 (L.gate c (fun j => (broadcast T c o D hd s j).pack) i a)
        | .step => if 0 < L.gate c (fun j => (broadcast T c o D hd s j).pack) i a then 1 else 0) = z := by
    funext a
    change max 0 ((secondLayer _ H p _).gate _ _ _ a) = _
    rw [second_gate,gate_relu]
  let delta := if c.index i = 0 then 0 else T.position (c.index i)
  have project (b : Fin T.width) : dot (fun a : Fin D => T.position a.val b) z = delta b := by
    by_cases h : c.index i = 0
    · simp [z,delta,h,dot]
    · let r : Fin D := ⟨c.index i%D,Nat.mod_lt _ hd⟩
      have test (a : Fin D) : a.val = c.index i%D ↔ a = r := by simp [r,Fin.ext_iff]
      simpa [dot,z,delta,h,test,mul_ite,r] using congrFun (period (c.index i)) b
  have bv : L.B.mulVec z = (primary (D:=D) delta).pack := by
    funext a
    change dot (L.B a) z = _
    channel_cases a by simp [L,secondLayer,Channels.pack,Channels.nil,primary,project]
  have applyAct := congrArg (fun z => L.resid c (fun j => (broadcast T c o D hd s j).pack) i + L.B.mulVec z) acts
  apply applyAct.trans
  rw [show L.resid c (fun j => (broadcast T c o D hd s j).pack) = _ from second_resid T c o D p hd s]
  change (marked T c o D hd s i).pack + L.B.mulVec z = _
  rw [bv,update_main]
  apply congrArg Channels.pack
  by_cases h : c.index i = 0 <;> simp [ready,marked,broadcast,base,initial,delta,h] <;> funext a <;> simp [Transformer.initial,h]

variable {d n : ℕ} (L : Layer d n) (x : P → State d D)

theorem main_resid :
    (mainLayer D p L).resid c (fun i => (x i).pack) =
      fun i => ({x i with main := L.resid c (fun j => (x j).main) i}).pack := by
  funext i b
  have out (h : Fin n) : output (mainHead D (L.heads h)) c (fun i => (x i).pack) i b =
      (primary (D:=D) (output (L.heads h) c (fun j => (x j).main) i)).pack b := by
    have sc : logits (mainHead D (L.heads h)) c (fun i => (x i).pack) = logits (L.heads h) c (fun j => (x j).main) := by
      funext i j; rw [logits,logits,main_score]; rfl
    unfold output
    rw [sc]
    change average _ (fun j => (mainMatrix D (L.heads h).value).mulVec (x j).pack b) = _
    simp only [main_action,average_main]; rfl
  change (x i).pack b + (∑ h, output ((mainLayer D p L).heads h) c _ i b) = _
  rw [Fin.sum_univ_add]
  simp only [mainLayer,Fin.append_left,Fin.append_right,silent_out,Finset.sum_const_zero,zero_add,out,sum_main]
  exact congrFun (update_main (x i) (fun u => ∑ h, output (L.heads h) c (fun j => (x j).main) i u)) b

theorem main_gate (i : P) (u : Fin L.hidden) :
    (mainLayer D p L).gate c (fun i => (x i).pack) i u = L.gate c (fun j => (x j).main) i u := by
  unfold Layer.gate
  rw [main_resid]
  exact congrArg (L.bias u+·) (dot_primary _ _)

theorem main_next :
    (mainLayer D p L).next c (fun i => (x i).pack) =
    fun i => ({x i with main := L.next c (fun j => (x j).main) i}).pack := by
  funext i
  let z (u : Fin L.hidden) : ℝ := match L.activation u with
    | .relu => max 0 (L.gate c (fun j => (x j).main) i u)
    | .step => if 0 < L.gate c (fun j => (x j).main) i u then 1 else 0
  have hidden : (fun u => match (mainLayer D p L).activation u with
        | .relu => max 0 ((mainLayer D p L).gate c (fun i => (x i).pack) i u)
        | .step => if 0 < (mainLayer D p L).gate c (fun i => (x i).pack) i u then 1 else 0) = z := by
    funext u; rw [main_gate]; rfl
  have bv : (mainLayer D p L).B.mulVec z = (primary (D:=D) (L.B.mulVec z)).pack := by
    funext a
    change dot ((mainLayer D p L).B a) z = _
    channel_cases a by simp [mainLayer,Channels.nil,Channels.pack,primary,dot,Matrix.mulVec,dotProduct]
  apply (congrArg (fun z => (mainLayer D p L).resid c (fun j => (x j).pack) i + (mainLayer D p L).B.mulVec z) hidden).trans
  rw [main_resid]
  change Channels.pack _ + (mainLayer D p L).B.mulVec z = _
  rw [bv,update_main]
  rfl

theorem main_safe (M : Margins) (hs : L.Safe c M (fun j => (x j).main)) :
    (mainLayer D p L).Safe c M (fun i => (x i).pack) := by
  refine ⟨?_,fun u hu i => by rw [main_gate]; exact hs.2 u hu i⟩
  intro h i j le
  induction h using Fin.addCases with
  | left h =>
    have eq : (mainLayer D p L).heads (h.castAdd n) = silent (width d D) p := by simp [mainLayer]
    change HeadSpec.AwayFromBoundaries _ _ (logits ((mainLayer D p L).heads _) c (fun j => (x j).pack) i j)
    rw [eq,logits,silent_score]
    simpa [silent,ordinary] using integer_margin p M 0
  | right h =>
    have eq : (mainLayer D p L).heads (h.natAdd D) = mainHead D (L.heads h) := by simp [mainLayer]
    change HeadSpec.AwayFromBoundaries _ _ (logits ((mainLayer D p L).heads _) c (fun j => (x j).pack) i j)
    rw [eq,logits,main_score]
    exact hs.1 h i j le

theorem main_stack (M : Margins) (ls : List (Layer d n)) (x : P → State d D) :
    (safeRun c M ls (fun j => (x j).main) → safeRun c M (ls.map (mainLayer D p)) (fun j => (x j).pack)) ∧
    (execute c (ls.map (mainLayer D p)) (fun j => (x j).pack) =
      fun i => ({x i with main := execute c ls (fun j => (x j).main) i}).pack) := by
  induction ls generalizing x with
  | nil => exact ⟨id,rfl⟩
  | cons L ls ih =>
    let y (i : P) : State d D := {x i with main := L.next c (fun j => (x j).main) i}
    have rec := ih y
    simp only [safeRun,execute,List.map_cons,List.foldl_cons,main_next]
    exact ⟨fun h => ⟨main_safe c D p L x M h.1,rec.1 h.2⟩,rec.2⟩

end
end Huang.Routing

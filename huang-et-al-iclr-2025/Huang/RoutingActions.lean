import Huang.RoutingModel

namespace Huang.Routing
open Communication LagLift
noncomputable section

variable {d D : ℕ}

@[simp] theorem dot_zero_left {n} (x : Vec n) : dot 0 x = 0 := by simp [dot]
@[simp] theorem dot_zero_right {n} (x : Vec n) : dot x 0 = 0 := by simp [dot]
@[simp] theorem dot_primary (v : Vec d) (x : State d D) : dot (primary (D:=D) v).pack x.pack = dot v x.main := by
  simp [Channels.dot_pack,primary,Channels.nil]
@[simp] theorem dot_phase (v : Vec D) (x : State d D) : dot (positional (d:=d) v).pack x.pack = dot v x.phase := by
  simp [Channels.dot_pack,positional,Channels.nil]
@[simp] theorem dot_constant (v : ℝ) (x : State d D) : dot (constant (d:=d) (D:=D) v).pack x.pack = v*x.unit := by
  simp [Channels.dot_pack,constant,Channels.nil]

theorem dot_select (u : Vec D) (i : Fin D) (z : ℝ) :
    dot (fun j => if j = i then z else 0) u = z*u i := by simp [dot,ite_mul]

theorem first_query (p : ℕ) (x : State d D) :
    (firstHead d D p).query.mulVec x.pack =
      (show State d D from ⟨0,0,0,0,magnitude p*x.unit,-magnitude p*x.unit⟩).pack := by
  unfold firstHead
  rw [Channels.mat_pack]
  apply congrArg Channels.pack
  simp [Channels.map,Channels.nil,Function.comp_def,Pi.zero_apply]
  exact ⟨rfl,rfl⟩

theorem first_value (p : ℕ) (x : State d D) :
    (firstHead d D p).value.mulVec x.pack = (copied x.phase).pack := by
  unfold firstHead
  rw [Channels.mat_pack]
  apply congrArg Channels.pack
  simp [Channels.map,Channels.nil,Function.comp_def,copied,unit_dot,Pi.zero_apply]
  exact ⟨rfl,rfl⟩

theorem second_query (p : ℕ) (a : Fin D) (x : State d D) :
    (secondHead d p a).query.mulVec x.pack =
    (show State d D from ⟨0,0,fun j => magnitude p*x.phase (rotate a j),0,0,-magnitude p*x.unit⟩).pack := by
  unfold secondHead
  rw [Channels.mat_pack]
  apply congrArg Channels.pack
  simp [Channels.map,Channels.nil,Function.comp_def,dot_select,Pi.zero_apply]
  exact ⟨rfl,rfl⟩

theorem second_value (p : ℕ) (a : Fin D) (x : State d D) :
    (secondHead d p a).value.mulVec x.pack =
    (indicator (fun i => if i = a then x.unit else 0)).pack := by
  unfold secondHead
  rw [Channels.mat_pack]
  apply congrArg Channels.pack
  simp [Channels.map,Channels.nil,Function.comp_def,indicator,apply_ite (fun v => dot v x.pack),Pi.zero_apply]
  exact ⟨rfl,rfl⟩

theorem main_action (A : Mat d d) (x : State d D) :
    (mainMatrix D A).mulVec x.pack = (primary (A.mulVec x.main)).pack := by
  unfold mainMatrix
  rw [Channels.mat_pack]
  apply congrArg Channels.pack
  simp [Channels.map,Channels.nil,Function.comp_def,primary,Channels.dot_pack,Pi.zero_apply]
  exact ⟨rfl,rfl⟩

def bilinear {n} (a : AttentionHead n) (x y : Vec n) := dot (a.key.mulVec x) (a.query.mulVec y)

theorem first_score (p : ℕ) (x y : State d D) :
    bilinear (firstHead d D p) x.pack y.pack = (x.sos-x.unit)*magnitude p*y.unit := by
  unfold bilinear
  rw [first_query,show (firstHead d D p).key = 1 from rfl,Matrix.one_mulVec,Channels.dot_pack]
  simp
  ring

theorem second_score (p : ℕ) (a : Fin D) (x y : State d D) :
    bilinear (secondHead d p a) x.pack y.pack =
    magnitude p * (dot x.copy (fun i => y.phase (rotate a i)) - x.unit*y.unit) := by
  unfold bilinear
  rw [second_query,show (secondHead d p a).key = 1 from rfl,Matrix.one_mulVec,Channels.dot_pack]
  simp only [dot_zero_right,zero_add,mul_zero,add_zero]
  unfold dot
  rw [mul_sub,Finset.mul_sum]
  have sum : (∑ i, x.copy i * (magnitude p * y.phase (rotate a i))) =
      ∑ i, magnitude p * (x.copy i*y.phase (rotate a i)) := Finset.sum_congr rfl fun _ _ => by ring
  rw [sum]
  ring

theorem main_score (a : AttentionHead d) (x y : State d D) :
    bilinear (mainHead D a) x.pack y.pack = bilinear a x.main y.main := by
  simp [bilinear,mainHead,main_action,primary,Channels.nil,Channels.dot_pack]

theorem silent_score {n} (p : ℕ) (x y : Vec n) : bilinear (silent n p) x y = 0 := by simp [bilinear,silent]

theorem phase_match (hd : 0 < D) (q o : ℕ) (a : Fin D) :
    dot (phaseAt D hd o) (fun i => phaseAt D hd (o+q) (rotate a i)) = if a.val = q%D then 1 else 0 := by
  unfold phaseAt
  rw [unit_dot]
  simp only [unitVec,Pi.single_apply,rotate,Fin.ext_iff]
  congr 1
  apply propext
  constructor
  · intro h
    have eq : (o+a.val)%D = (o+q)%D := by simpa [Nat.mod_add_mod] using h
    have modEq : Nat.ModEq D a.val q := Nat.ModEq.add_left_cancel' o eq
    simpa [Nat.ModEq,Nat.mod_eq_of_lt a.isLt] using modEq
  · intro h
    rw [h]
    simp [Nat.add_mod]

end
end Huang.Routing

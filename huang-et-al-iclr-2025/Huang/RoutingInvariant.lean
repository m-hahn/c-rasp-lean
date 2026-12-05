import Huang.RoutingState
import Huang.ValuePaths

namespace Huang.Routing
open Communication Transformer
noncomputable section

variable {σ : Type} (T : Transformer σ) (D p : ℕ) (hd : 0 < D)

inductive Kind : AttentionHead (width T.width D) → Prop
  | none : Kind (silent _ p)
  | first : Kind (firstHead T.width D p)
  | second (a : Fin D) : Kind (secondHead T.width p a)
  | original (h : T.HeadIndex) : Kind (mainHead D (T.atHead h))

theorem layers {L} (hl : L ∈ (core T D p hd).layers) :
    L = firstLayer T.width D T.heads p ∨
    L = secondLayer T.width T.heads p (fun i : Fin D => T.position i.val) ∨
    ∃ l : T.LayerIndex, L = mainLayer D p (T.layers.get l) := by
  rcases List.mem_cons.mp hl with h|hl
  · exact Or.inl h
  rcases List.mem_cons.mp hl with h|hl
  · exact Or.inr (Or.inl h)
  obtain ⟨L,hmem,rfl⟩ := List.mem_map.mp hl
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem hmem
  exact Or.inr (Or.inr ⟨⟨i,lt⟩,rfl⟩)

theorem kind {L} (hl : L ∈ (core T D p hd).layers) (h) : Kind T D p (L.heads h) := by
  rcases layers T D p hd hl with rfl|rfl|⟨l,rfl⟩
  · dsimp [firstLayer]
    split <;> constructor
  · induction h using Fin.addCases with
    | left h => simp [secondLayer,Kind.second]
    | right h => simp [secondLayer,Kind.none]
  · induction h using Fin.addCases with
    | left h => simp [mainLayer,Kind.none]
    | right h => simpa [mainLayer,atHead] using Kind.original (T:=T) (D:=D) (p:=p) (l,h)

theorem head_kind (h : (core T D p hd).HeadIndex) : Kind T D p ((core T D p hd).atHead h) :=
  kind T D p hd (List.get_mem ..) h.2

inductive PosForm where | phase | copy | zero

def PosForm.state {d D} (f : PosForm) (v : Vec D) : State d D :=
  match f with | .phase => positional v | .copy => copied v | .zero => Channels.nil

def Static {d D} (v : Vec (width d D)) :=
  ∃ x : State d D, x.phase = 0 ∧ x.copy = 0 ∧ v = x.pack

theorem static_zero {d D} : Static (d:=d) (D:=D) 0 :=
  ⟨Channels.nil,rfl,rfl,Channels.pack_nil.symm⟩

theorem static_main {d D} (u : Vec d) : Static (primary (D:=D) u).pack := ⟨_,rfl,rfl,rfl⟩

variable {T D p}
private theorem value_pos {a} (h : Kind T D p a) (f : PosForm) :
    ∃ g : PosForm, ∀ v : Vec D, a.value.mulVec (f.state (d:=T.width) v).pack = (g.state v).pack := by
  cases h with
  | none => exact ⟨.zero,fun _ => by rw [show (silent _ _).value = 0 from rfl,Matrix.zero_mulVec]; exact Channels.pack_nil.symm⟩
  | first => exact ⟨match f with | .phase => .copy | _ => .zero,fun v => by
      cases f <;> rw [first_value] <;> rfl⟩
  | second a =>
    refine ⟨.zero,fun v => ?_⟩
    rw [second_value]
    cases f <;> simp [PosForm.state,positional,copied,indicator,Channels.nil]
    all_goals rfl
  | original h =>
    refine ⟨.zero,fun v => ?_⟩
    change (mainMatrix D _).mulVec _ = _
    rw [main_action]
    cases f <;> simp [PosForm.state,positional,copied,primary,Channels.nil]

private theorem value_static {a} (h : Kind T D p a) {v} (s : Static (d:=T.width) (D:=D) v) :
    Static (d:=T.width) (D:=D) (a.value.mulVec v) := by
  obtain ⟨x,ph,_,rfl⟩ := s
  cases h with
  | none => rw [show (silent _ _).value = 0 from rfl,Matrix.zero_mulVec]; exact static_zero
  | first =>
    rw [first_value,ph]
    exact ⟨_,rfl,rfl,rfl⟩
  | second a => rw [second_value]; exact ⟨_,rfl,rfl,rfl⟩
  | original h => change Static ((mainMatrix D _).mulVec _); rw [main_action]; exact static_main _

theorem paths {ls : List (Layer (width T.width D) (D+T.heads))} {S}
    (heads : ∀ L ∈ ls, ∀ h, Kind T D p (L.heads h)) (hs : S ∈ valuePaths ls) :
    (∀ f : PosForm, ∃ g : PosForm, ∀ v : Vec D, S.mulVec (f.state (d:=T.width) v).pack = (g.state v).pack) ∧
    ∀ v, Static (d:=T.width) (D:=D) v → Static (d:=T.width) (D:=D) (S.mulVec v) := by
  induction ls generalizing S with
  | nil => obtain rfl : S = 1 := hs; exact ⟨fun f => ⟨f,fun v => Matrix.one_mulVec _⟩,fun v hv => by simpa using hv⟩
  | cons L ls ih =>
    have tail := fun u hu => heads u (List.mem_cons_of_mem _ hu)
    rcases hs with hs|⟨U,hu,h,rfl⟩
    · exact ih tail hs
    · obtain ⟨a,b⟩ := ih tail hu
      have head := heads L List.mem_cons_self h
      constructor
      · intro f
        obtain ⟨g,hg⟩ := value_pos head f
        obtain ⟨t,ht⟩ := a g
        exact ⟨t,fun v => by rw [← Matrix.mulVec_mulVec,hg,ht]⟩
      · intro v hv
        rw [← Matrix.mulVec_mulVec]
        exact b _ (value_static head hv)

private theorem static_source {v} (hs : (core T D p hd).source v) : Static (d:=T.width) (D:=D) v := by
  rcases hs with ⟨a,rfl⟩|⟨l,j,h⟩
  · exact ⟨_,rfl,rfl,rfl⟩
  · have H := layers T D p hd (List.get_mem (core T D p hd).layers l)
    generalize he : (core T D p hd).layers.get l = L at j h H
    rcases H with rfl|rfl|⟨m,rfl⟩
    · exact Fin.elim0 j
    · let u : Vec T.width := fun a => T.position j.val a
      apply Exists.intro (primary (D:=D) u)
      exact ⟨rfl,rfl,(funext h).trans (by funext a; channel_cases a by simp [secondLayer,Channels.pack,primary,Channels.nil,u])⟩
    · let u : Vec T.width := fun a => (T.layers.get m).B a j
      apply Exists.intro (primary (D:=D) u)
      exact ⟨rfl,rfl,(funext h).trans (by funext a; channel_cases a by simp [mainLayer,Channels.pack,primary,Channels.nil,u])⟩

private theorem static_row {v} (hs : (core T D p hd).readRow v) : Static (d:=T.width) (D:=D) v := by
  rcases hs with ⟨a,rfl⟩|⟨l,j,rfl⟩
  · exact static_main _
  · have H := layers T D p hd (List.get_mem (core T D p hd).layers l)
    generalize he : (core T D p hd).layers.get l = L at j H ⊢
    rcases H with rfl|rfl|⟨m,rfl⟩
    · exact Fin.elim0 j
    · exact ⟨_,rfl,rfl,rfl⟩
    · exact static_main _

private theorem dot_pos_static (f : PosForm) (v : Vec D) (x : State T.width D) (ph : x.phase = 0) (cp : x.copy = 0) :
    dot x.pack (f.state v).pack = 0 := by
  cases f <;> simp [Channels.dot_pack,PosForm.state,positional,copied,Channels.nil,ph,cp]

private theorem scalar_mixed {a} (h : Kind T D p a) (f : PosForm) (v : Vec D)
    {u} (hu : Static (d:=T.width) (D:=D) u) :
    bilinear a u (f.state v).pack = 0 ∧ bilinear a (f.state v).pack u = 0 := by
  obtain ⟨x,ph,cp,rfl⟩ := hu
  cases h <;> cases f <;>
    simp only [PosForm.state,first_score,second_score,main_score,silent_score] <;>
    simp [positional,copied,Channels.nil,ph,cp,bilinear,dot]

set_option maxHeartbeats 800000 in
private theorem scalar_pos {a} (h : Kind T D p a) (f g : PosForm) (i j o : ℕ) :
    bilinear a (f.state (phaseAt D hd i)).pack (g.state (phaseAt D hd j)).pack =
    bilinear a (f.state (phaseAt D hd (i+o))).pack (g.state (phaseAt D hd (j+o))).pack := by
  have shift (r : Fin D) (i j o : ℕ) :
      dot (phaseAt D hd i) (fun u => phaseAt D hd j (rotate r u)) =
      dot (phaseAt D hd (i+o)) (fun u => phaseAt D hd (j+o) (rotate r u)) := by
    unfold phaseAt
    rw [unit_dot,unit_dot]
    simp only [unitVec,Pi.single_apply,rotate,Fin.ext_iff,Nat.mod_add_mod]
    have eq : (i+r.val)%D = j%D ↔ (i+o+r.val)%D = (j+o)%D := by
      change Nat.ModEq D (i+r.val) j ↔ Nat.ModEq D (i+o+r.val) (j+o)
      rw [show i+o+r.val = (i+r.val)+o by omega]
      exact ⟨fun h => h.add_right o,fun h => Nat.ModEq.add_right_cancel' o h⟩
    simp [eq]
  cases h with
  | none => rw [silent_score,silent_score]
  | first => cases f <;> cases g <;> rw [first_score,first_score] <;> rfl
  | original h => cases f <;> cases g <;> rw [main_score,main_score] <;> rfl
  | second a =>
    cases f <;> cases g <;> rw [second_score,second_score] <;>
      simp only [PosForm.state,positional,copied,Channels.nil,Pi.zero_apply,mul_zero,sub_zero,dot_zero_left] <;>
      first | rw [shift a i j o] | simp [dot]

theorem invariant (w : ℕ) : (core T D p hd).Invariant w := by
  let C := core T D p hd
  have path {S} (hs : S ∈ valuePaths C.layers) := paths (p:=p) (fun _ hl => kind T D p hd hl) hs
  have pe (i) : C.position i = (PosForm.phase.state (d:=T.width) (phaseAt D hd i)).pack := rfl
  constructor
  · intro h A hA B hB
    obtain ⟨f,hf⟩ := (path hA).1 .phase
    obtain ⟨g,hg⟩ := (path hB).1 .phase
    have H := head_kind T D p hd h
    constructor
    · intro i j o _ _
      change bilinear _ (A.mulVec (C.position i)) (B.mulVec (C.position j)) =
        bilinear _ (A.mulVec (C.position _)) (B.mulVec (C.position _))
      simp only [pe,hf,hg]
      exact scalar_pos hd H f g i j o
    · intro v hv i j _ _
      have a := (path hA).2 _ (static_source hd hv)
      have b := (path hB).2 _ (static_source hd hv)
      change bilinear _ _ (B.mulVec (C.position i)) = bilinear _ _ (B.mulVec (C.position j)) ∧
        bilinear _ (A.mulVec (C.position i)) _ = bilinear _ (A.mulVec (C.position j)) _
      simp only [pe,hf,hg]
      exact ⟨(scalar_mixed H g _ a).1.trans (scalar_mixed H g _ a).1.symm,
        (scalar_mixed H f _ b).2.trans (scalar_mixed H f _ b).2.symm⟩
  · intro A hA v hv i j _ _
    obtain ⟨f,hf⟩ := (path hA).1 .phase
    obtain ⟨x,ph,cp,rfl⟩ := static_row hd hv
    change dot x.pack (A.mulVec (C.position i)) = dot x.pack (A.mulVec (C.position j))
    simp only [pe,hf]
    rw [dot_pos_static f _ x ph cp,dot_pos_static f _ x ph cp]

theorem raw_zero (h : (core T D p hd).HeadIndex) (j : ℕ) : (core T D p hd).raw h j = 0 := by
  change bilinear _ (positional _).pack (positional _).pack = 0
  have zero {a} (h : Kind T D p a) (u v : Vec D) :
      bilinear a (positional u).pack (positional v).pack = 0 := by
    cases h <;> simp only [silent_score,first_score,second_score,main_score] <;>
      simp [positional,Channels.nil,bilinear]
  exact zero (head_kind T D p hd h) _ _

end
end Huang.Routing

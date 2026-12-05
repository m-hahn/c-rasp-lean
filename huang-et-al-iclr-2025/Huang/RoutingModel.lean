import Huang.RoutingWeights
import Huang.LagLift

namespace Huang.Routing
open Communication LagLift
noncomputable section

/-- Auxiliary phase, copied SOS phase, phase indicator, SOS indicator and
constant channels alongside the simulated residual stream. -/
structure Channels (α : Type) (d D : ℕ) where
  main : Fin d → α
  phase : Fin D → α
  copy : Fin D → α
  mark : Fin D → α
  sos : α
  unit : α

abbrev width (d D : ℕ) := d + (D + (D + (D + 2)))

namespace Channels
variable {α β : Type} {d D : ℕ}

def pack (x : Channels α d D) : Fin (width d D) → α :=
  Fin.append x.main (Fin.append x.phase (Fin.append x.copy (Fin.append x.mark ![x.sos,x.unit])))

def map (f : α → β) (x : Channels α d D) : Channels β d D :=
  ⟨f ∘ x.main,f ∘ x.phase,f ∘ x.copy,f ∘ x.mark,f x.sos,f x.unit⟩

def nil [Zero α] : Channels α d D := ⟨0,0,0,0,0,0⟩

theorem pack_map (f : α → β) (x : Channels α d D) : (map f x).pack = f ∘ x.pack := by
  have app {a b} (u : Fin a → α) (v : Fin b → α) :
      f ∘ Fin.append u v = Fin.append (f ∘ u) (f ∘ v) := by
    funext i
    induction i using Fin.addCases <;> simp [Function.comp_apply]
  have two : f ∘ ![x.sos,x.unit] = ![f x.sos,f x.unit] := by funext i; fin_cases i <;> rfl
  simp only [pack,map,app,two]

theorem pack_nil : (nil : Channels ℝ d D).pack = 0 := by
  funext i
  unfold pack
  induction i using Fin.addCases with
  | left i => simp [nil]
  | right i =>
    induction i using Fin.addCases with
    | left i => simp [nil]
    | right i =>
      induction i using Fin.addCases with
      | left i => simp [nil]
      | right i =>
        induction i using Fin.addCases with
        | left i => simp [nil]
        | right i => fin_cases i <;> simp [nil]

theorem dot_pack (x y : Channels ℝ d D) :
    dot x.pack y.pack = dot x.main y.main + (dot x.phase y.phase + (dot x.copy y.copy +
      (dot x.mark y.mark + (x.sos*y.sos + x.unit*y.unit)))) := by
  simp only [pack,dot_append]
  congr 4
  simp [dot,Fin.sum_univ_two]

theorem mat_pack {a e b f : ℕ} (rows : Channels (Vec (width b f)) a e) (x : Channels ℝ b f) :
    Matrix.mulVec (rows.pack : Mat (width a e) (width b f)) x.pack = (map (fun v => dot v x.pack) rows).pack := by
  rw [pack_map]; rfl

theorem pack_all (p : α → Prop) (x : Channels α d D) (hm : ∀ i, p (x.main i))
    (hf : ∀ i, p (x.phase i)) (hc : ∀ i, p (x.copy i)) (hz : ∀ i, p (x.mark i)) (hs : p x.sos) (ho : p x.unit) :
    ∀ a, p (x.pack a) := by
  have app {a b : ℕ} {u : Fin a → α} {v : Fin b → α} (hu : ∀ i, p (u i)) (hv : ∀ i, p (v i)) :
      ∀ i, p (Fin.append u v i) := by
    intro i
    induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> first | apply hu | apply hv
  apply app hm (app hf (app hc (app hz ?_)))
  intro i
  fin_cases i <;> assumption

end Channels

abbrev State (d D : ℕ) := Channels ℝ d D
variable {d D H : ℕ}

def primary (u : Vec d) : State d D := { (Channels.nil (d:=d) (D:=D)) with main := u }
def positional (f : Vec D) : State d D := { (Channels.nil (d:=d) (D:=D)) with phase := f }
def copied (f : Vec D) : State d D := { (Channels.nil (d:=d) (D:=D)) with copy := f }
def indicator (f : Vec D) : State d D := { (Channels.nil (d:=d) (D:=D)) with mark := f }
def constant (z : ℝ) : State d D := { (Channels.nil (d:=d) (D:=D)) with unit := z }
def token (u : Vec d) (s : ℝ) : State d D := { (Channels.nil (d:=d) (D:=D)) with main := u,sos := s,unit := 1 }

def unitVec (i : Fin D) : Vec D := Pi.single i 1
theorem unit_dot (i : Fin D) (u : Vec D) : dot (unitVec i) u = u i := by
  change Pi.single _ _ ⬝ᵥ _ = _
  rw [single_dotProduct,one_mul]

def ordinary (p : ℕ) : HeadSpec := ⟨p,fun _ => 0,0,fun _ _ => rfl⟩
def silent (n p : ℕ) : AttentionHead n := ⟨0,0,0,ordinary p⟩

def firstHead (d D p : ℕ) : AttentionHead (width d D) where
  key := 1
  query := (show Channels (Vec (width d D)) d D from { (Channels.nil (d:=d) (D:=D)) with
    sos := (constant (magnitude p)).pack, unit := (constant (-magnitude p)).pack }).pack
  value := (show Channels (Vec (width d D)) d D from { (Channels.nil (d:=d) (D:=D)) with
    copy := fun i => (positional (unitVec i)).pack }).pack
  spec := ordinary p

def firstLayer (d D H p : ℕ) : Layer (width d D) (D+H) where
  heads h := if h.val = 0 then firstHead d D p else silent _ p
  hidden := 0
  A := 0
  bias := 0
  B := 0
  activation := fun _ => .relu

def rotate (a i : Fin D) : Fin D := ⟨(i.val+a.val)%D,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def secondHead (d p : ℕ) (a : Fin D) : AttentionHead (width d D) where
  key := 1
  query := (show Channels (Vec (width d D)) d D from { (Channels.nil (d:=d) (D:=D)) with
    copy := fun i => (positional (fun j => if j = rotate a i then magnitude p else 0)).pack
    unit := (constant (-magnitude p)).pack }).pack
  value := (show Channels (Vec (width d D)) d D from { (Channels.nil (d:=d) (D:=D)) with
    mark := fun i => if i = a then (constant 1).pack else 0 }).pack
  spec := ordinary p

def secondLayer (d H p : ℕ) (pos : Fin D → Vec d) : Layer (width d D) (D+H) where
  heads := Fin.append (secondHead d p) (fun _ => silent _ p)
  hidden := D
  A i := (show State d D from { (Channels.nil (d:=d) (D:=D)) with mark := unitVec i, sos := -1 }).pack
  bias := 0
  B := (show Channels (Vec D) d D from { (Channels.nil (d:=d) (D:=D)) with main := fun j i => pos i j }).pack
  activation := fun _ => .relu

def mainMatrix (D : ℕ) (A : Mat d d) : Mat (width d D) (width d D) :=
  (show Channels (Vec (width d D)) d D from { (Channels.nil (d:=d) (D:=D)) with main := fun i => (primary (D:=D) (A i)).pack }).pack

def mainHead (D : ℕ) (a : AttentionHead d) : AttentionHead (width d D) :=
  ⟨mainMatrix D a.key,mainMatrix D a.query,mainMatrix D a.value,a.spec⟩

def mainLayer (D p : ℕ) (L : Layer d H) : Layer (width d D) (D+H) where
  heads := Fin.append (fun _ => silent _ p) (fun h => mainHead D (L.heads h))
  hidden := L.hidden
  A i := (primary (D:=D) (L.A i)).pack
  bias := L.bias
  B := (show Channels (Vec L.hidden) d D from { (Channels.nil (d:=d) (D:=D)) with main := L.B }).pack
  activation := L.activation

def phaseAt (D : ℕ) (hd : 0 < D) (i : ℕ) := unitVec (⟨i%D,Nat.mod_lt _ hd⟩ : Fin D)

def core {σ} (T : Transformer σ) (D p : ℕ) (hd : 0 < D) : Transformer σ where
  width := width T.width D
  heads := D+T.heads
  embed a := (token (D:=D) (T.embed a + if a.isNone then T.position 0 else 0) (if a.isNone then 1 else 0)).pack
  position j := (positional (d:=T.width) (phaseAt D hd j)).pack
  layers := firstLayer T.width D T.heads p :: secondLayer T.width T.heads p (fun i : Fin D => T.position i.val) ::
    T.layers.map (mainLayer D p)
  readout s := (primary (D:=D) (T.readout s)).pack

end
end Huang.Routing

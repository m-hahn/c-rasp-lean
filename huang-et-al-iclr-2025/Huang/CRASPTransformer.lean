import Huang.CRASPTape

namespace Huang.CRASP
open Communication Transformer
noncomputable section

variable {σ : Type} [DecidableEq σ] {np : Prop} {xs : List (Stream σ)}

def constantReg (n : ℕ) : Fin (n+2) := 0
def ordinaryReg (n : ℕ) : Fin (n+2) := 1
def registers (n : ℕ) : Fin n ↪ Fin (n+2) :=
  ⟨fun i => i.succ.succ,fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)⟩

def labelRow {n} (out : Fin n) (yes no a : σ) (r : Fin (n+2)) : ℤ :=
  if a=yes then pick (registers n out) r else if a=no then pick (constantReg n) r - pick (registers n out) r else 0

def Tape.model (t : Tape σ np xs) (out : Fin xs.length) (yes no : σ) : Transformer σ where
  width := xs.length+2
  heads := 1
  embed a r := ((Fin.cases 1 (Fin.cases (flag a.isSome) (t.embed a)) r : ℤ) : ℝ)
  position i r := ((Fin.cases 0 (Fin.cases 0 (t.position i)) r : ℤ) : ℝ)
  layers := (t.layers (constantReg _) (ordinaryReg _) (registers _)).map ILayer.layer
  readout a r := (labelRow out yes no a r : ℤ)

section
omit [DecidableEq σ]

private theorem multiple_period {α} (f : ℕ → α) {p : ℕ} (h : ∀ i, f (i+p) = f i) (k i : ℕ) :
    f (i+p*k) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

theorem Tape.period (t : Tape σ np xs) : ∃ p : ℕ+, ∀ i, t.position (i+p.val) = t.position i := by
  induction t with
  | nil => exact ⟨1,fun _ => funext (fun j => j.elim0)⟩
  | @push xs prev op ok ih =>
    obtain ⟨p,hp⟩ := ih
    have single : ∃ q : ℕ+, ∀ i, op.position (i+q.val) = op.position i := by
      cases op with
      | phase φ => exact ⟨φ.period, fun i => congrArg flag (φ.periodic i)⟩
      | _ => exact ⟨1,fun _ => rfl⟩
    obtain ⟨q,hq⟩ := single
    refine ⟨p*q,fun i => funext (Fin.cases ?_ (fun j => ?_))⟩
    · change op.position (i+p.val*q.val) = op.position i
      rw [Nat.mul_comm]; exact multiple_period _ hq _ _
    · exact congrFun (multiple_period _ hp q.val i) j

theorem Tape.no_position (t : Tape σ np xs) (h : np) : ∀ i j, t.position i j = 0 := by
  induction t with
  | nil => exact fun _ j => j.elim0
  | push prev op ok ih =>
    intro i j
    refine Fin.cases ?_ (ih i) j
    cases op <;> first | rfl | exact (ok h).elim

theorem Tape.no_shift {d} (t : Tape σ np xs) (h : np) (one live : Fin d) (slot : Fin xs.length → Fin d) :
    ∀ l ∈ t.layers one live slot, l.shift = false := by
  induction t with
  | nil => simp [layers]
  | push prev op ok ih =>
    intro l mem
    rcases List.mem_append.mp mem with hl|hl
    · exact ih _ l hl
    · cases op <;> simp_all [Op.layers,gateLayer,headLayer,Op.OK]
      exact (ok h).elim

end

theorem Tape.parameters (t : Tape σ np xs) (out : Fin xs.length) (yes no : σ) :
    LimitParameters .separate (t.model out yes no) := by
  let T := t.model out yes no
  obtain ⟨p,hp⟩ := t.period
  have int (v : ℤ) := Routing.integer_grid 0 v
  have layer {l : T.LayerIndex} : ∃ b : ILayer T.width, T.layers.get l = b.layer := by
    obtain ⟨b,_,eq⟩ := List.mem_map.mp (T.layers.get_mem l)
    exact ⟨b,eq.symm⟩
  refine ⟨⟨p,fun i => ?_⟩,0,0,trivial,fun _ => ?_,fun h => ?_⟩
  · funext r
    simp only [model,hp]
  · refine ⟨fun _ _ => int _,fun _ _ _ => int _,fun _ _ => int _,?_,?_⟩
    · intro h i j
      obtain ⟨b,eq⟩ := layer (l:=h.1)
      change OnGrid 0 (((T.layers.get h.1).heads h.2).key i j) ∧ _
      unfold atHead
      rw [eq]
      exact ⟨int _,int _,int _⟩
    · intro l
      obtain ⟨b,eq⟩ := layer (l:=l)
      change (∀ i j, OnGrid 0 ((T.layers.get l).A i j)) ∧ _
      rw [eq]
      exact ⟨fun _ _ => int _,fun _ _ => int _,fun _ => int _⟩
  · obtain ⟨b,eq⟩ := layer (l:=h.1)
    change ((T.layers.get h.1).heads h.2).spec.precision = 0 ∧ _
    unfold atHead
    rw [eq]
    exact ⟨rfl,fun _ => int _⟩

theorem Tape.nope (t : Tape σ np xs) (out : Fin xs.length) (yes no : σ) (h : np) :
    let T := t.model out yes no
    (∀ i, T.position i = 0) ∧ ∀ a : T.HeadIndex, ∀ j, (T.atHead a).spec.position j = 0 := by
  dsimp only
  constructor
  · intro i
    funext j
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun u => ?_) k) j <;>
      simp only [model,Fin.cases_zero,Fin.cases_succ,Pi.zero_apply,Int.cast_zero,t.no_position h]
  · intro a j
    let T := t.model out yes no
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp (T.layers.get_mem a.1)
    change ((T.layers.get a.1).heads a.2).spec.position j = 0
    rw [← eq]
    simp [ILayer.layer,localScore,t.no_shift h _ _ _ b hb]

variable {P : Type} [Fintype P] {c : Context σ P} {w : ℕ → σ}

theorem Tape.run (t : Tape σ np xs) (out : Fin xs.length) (yes no : σ) (ne : yes ≠ no)
    (b : (ℕ → σ) → ℕ → Bool) (val : xs.get out = fun u j => bit (b u j)) (F : Frame c w) :
    let T := t.model out yes no
    safeRun c margins T.layers (initial c 0 T) ∧ ∀ i a, readScores c 0 T i a =
      if a = (if b w (c.index i) then yes else no) then 1 else 0 := by
  let T := t.model out yes no
  let n := xs.length
  let one := constantReg n
  let live := ordinaryReg n
  let slot := registers n
  let s := initial c 0 T
  have hc (i) : s i one = 1 := by simp [s,initial,T,model,one,constantReg]
  have hl (i) : s i live = bit (CRASP.live (c.index i)) := by
    change (↑(flag (c.token i).isSome) : ℝ) + ↑(0:ℤ) = _
    rw [F.token_eq]; by_cases h : c.index i=0 <;> simp [token,CRASP.live,h]
  have ha (j) : one ≠ slot j := by intro e; have := congrArg Fin.val e; simp [slot,registers,one,constantReg] at this
  have hb (j) : live ≠ slot j := by intro e; have := congrArg Fin.val e; simp [slot,registers,live,ordinaryReg] at this
  obtain ⟨safe,vals,keep⟩ := t.correct F one live slot ha hb s hc hl
    (fun i j => by simp [s,initial,T,model,slot,registers])
  refine ⟨safe,fun i a => ?_⟩
  let z := execute c T.layers s i
  have z₁ : z one = 1 := (keep i one ha).trans (hc i)
  have z₂ : z (slot out) = bit (b w (c.index i)) := (vals i out).trans (by rw [val])
  change applyRow (labelRow out yes no a) z = _
  by_cases y : a=yes
  · subst a
    rw [show labelRow out yes no yes = pick (slot out) from funext (fun j => by simp [labelRow,slot,n]),apply_pick]
    rw [z₂]
    cases b w (c.index i) <;> simp [bit,ne]
  · by_cases n' : a=no
    · subst a
      rw [show labelRow out yes no no = (fun j => pick one j - pick (slot out) j) from
        funext (fun j => by simp [labelRow,y,one,slot,n])]
      have eq : applyRow (fun j => pick one j - pick (slot out) j) z = z one-z (slot out) := by
        simp [applyRow,dot,pick,sub_mul,Finset.sum_sub_distrib,ite_mul]
      rw [eq,z₁,z₂]
      cases b w (c.index i) <;> simp [bit,ne.symm]
    · rw [show labelRow out yes no a = (fun _ => 0) from funext (fun j => by simp [labelRow,y,n']),apply_zero]
      cases b w (c.index i) <;> simp [y,n']

end
end Huang.CRASP

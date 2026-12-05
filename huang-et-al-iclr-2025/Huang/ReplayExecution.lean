import Huang.ReplayProducts

namespace Huang.PeriodicLift
open Transformer Communication Replay
noncomputable section

variable {σ P I : Type} [Fintype P] [Fintype I] {T : Transformer σ} {D R k w : ℕ} (W : Window T D R k w)
variable {c : Context σ P} {o : ℕ}
variable (hw : ∀ i, c.index i + o < w) (hk : ∀ i, c.index i < k)
variable (ls tail : List (Layer T.width T.heads)) (parts : ls++tail = T.layers)
variable {A : I → Vec T.width} {B : I → Vec (T.width+D)} (cols : Correspond (c:=c) (o:=o) ls A B)
variable (x : P → I → ℝ)
include W hw parts cols

omit [Fintype P] in
theorem read_stream (v : Vec T.width) (hv : T.readRow v) (i : P) :
    dot v (stream (before c o) A x i) = dot (Fin.append v 0) (stream (after c) B x i) := by
  change v ⬝ᵥ (_+_) = Fin.append v 0 ⬝ᵥ (_+_)
  rw [dotProduct_add, dotProduct_add]
  change dot v _ + dot v (mix _ _) = dot (Fin.append v 0) _ + dot (Fin.append v 0) (mix _ _)
  rw [read_plain W hw v hv i, dot_mix, dot_mix]
  exact congrArg (_+·) (Finset.sum_congr rfl fun al _ => congrArg (x i al * ·) (read_column W hw ls tail parts v hv (cols al)))

include hk
omit [Fintype P] in
theorem score (l : T.LayerIndex) (h : Fin T.heads) (i j : P) (le : c.index j ≤ c.index i) :
    (T.layers.get l).score c (stream (before c o) A x) h i j =
      (layer T.position D R (T.layers.get l)).score c (stream (after c) B x) h i j := by
  let a := T.atHead (l,h)
  change act a (_+mix A _) (_+mix A _) + a.spec.position _ =
      act (head T.position D R a) (_+mix B _) (_+mix B _) + (head T.position D R a).spec.position _
  rw [score_expansion,score_expansion]
  have pc := plain_pair W hw (l,h) i j le
  have pq i u := plain_dynamic W hw hk ls tail parts (l,h) i (cols u)
  have both u v := dynamic_pair W hw hk ls tail parts (l,h) (cols u) (cols v)
  change act a _ _ + _ = act (head T.position D R a) _ _ + _ at pc
  dsimp only [a]
  have dl u := (pq i u).2
  have dr u := (pq j u).1
  simp only [← both, ← dl, ← dr]
  linarith only [pc]

theorem att_coeff (l : T.LayerIndex) :
    attCoeff (T.layers.get l) (before c o) A c x =
      attCoeff (layer T.position D R (T.layers.get l)) (after c) B c x := by
  have weights (h : Fin T.heads) (i : P) : c.weights (T.atHead (l,h)).spec.precision
      ((T.layers.get l).score c (stream (before c o) A x) h) i =
      c.weights (T.atHead (l,h)).spec.precision
      ((layer T.position D R (T.layers.get l)).score c (stream (after c) B x) h) i := by
    funext j
    by_cases le : c.index j ≤ c.index i
    · simp only [Context.weights, le, if_true, score W hw hk ls tail parts cols x l h i j le]
    · simp [Context.weights, le]
  funext i a
  change Sum.elim (x i) _ a = Sum.elim (x i) _ a
  congr 1
  funext z
  exact congrArg (fun wt : P → NNReal => Sum.elim (fun j => (wt j : ℝ) / ∑ t, (wt t : ℝ))
    (fun a => average wt (fun j => x j a)) z.2) (weights z.1 i)

variable (L : Layer T.width T.heads) (rest : List (Layer T.width T.heads))
variable (hp : ls++L::rest = T.layers) (l : T.LayerIndex) (hl : T.layers.get l = L)
omit parts
include hp hl

theorem gate (i : P) (u : Fin L.hidden) :
    L.gate c (stream (before c o) A x) i u =
      (layer T.position D R L).gate c (stream (after c) B x) i u := by
  subst L
  simp only [Layer.gate, Replay.resid]
  rw [← att_coeff W hw hk ls _ hp cols x l]
  congr 1
  have nextParts : (ls++[T.layers.get l])++rest = T.layers := by simpa using hp
  exact read_stream W hw _ rest nextParts (att_columns _ R (residue c) cols) _ _ (Or.inr ⟨l,u,rfl⟩) i

theorem next_coeff :
    nextCoeff L (before c o) A c x = nextCoeff (layer T.position D R L) (after c) B c x := by
  subst L
  have hg := gate W hw hk ls cols x _ rest hp l rfl
  have ha := att_coeff W hw hk ls _ hp cols x l
  funext i a
  cases a with
  | inl a => exact congrFun (congrFun ha i) a
  | inr u =>
    change hidden (T.layers.get l) (before c o) A c x i u =
      hidden (layer T.position D R (T.layers.get l)) (after c) B c x i u
    unfold Replay.hidden
    rw [hg]
    rfl

theorem safe (M : Margins) :
    L.Safe c M (stream (before c o) A x) ↔ (layer T.position D R L).Safe c M (stream (after c) B x) := by
  subst L
  have hs := score W hw hk ls _ hp cols x l
  have hg := gate W hw hk ls cols x _ rest hp l rfl
  constructor
  · rintro ⟨a,g⟩
    exact ⟨fun h i j le => by rw [← hs h i j le]; exact a h i j le,
      fun u hu i => by rw [← hg]; exact g u hu i⟩
  · rintro ⟨a,g⟩
    exact ⟨fun h i j le => by rw [hs h i j le]; exact a h i j le,
      fun u hu i => by rw [hg]; exact g u hu i⟩

end
end Huang.PeriodicLift

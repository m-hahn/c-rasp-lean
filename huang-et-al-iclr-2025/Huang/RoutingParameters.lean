import Huang.RoutingInvariant

namespace Huang.Routing
open Communication Transformer
noncomputable section

variable {σ : Type} (T : Transformer σ) (D p : ℕ) (hd : 0 < D)

theorem parameters {b : ℕ} (g : ∀ w, T.ParametersOnGrid w b)
    (log : ∀ h : T.HeadIndex, (T.atHead h).spec.precision = p ∧ ∀ j, OnGrid b ((T.atHead h).spec.position j)) :
    LimitParameters .separate (core T D p hd) := by
  let C := core T D p hd
  let good := OnGrid b
  have zero : good 0 := OnGrid.zero b
  have one : good 1 := by simpa [good] using integer_grid b 1
  have neg : good (-1) := by simpa [good] using integer_grid b (-1)
  have mag : good (magnitude p) := by simpa [good,magnitude] using integer_grid b ((p:ℤ)+2)
  have nmag : good (-magnitude p) := by simpa [good,magnitude] using integer_grid b (-((p:ℤ)+2))
  have arr {n} (i : Fin n) (j) : good (unitVec i j) := by unfold unitVec; rw [Pi.single_apply]; split <;> assumption
  have zrow {n : ℕ} : ∀ j : Fin n, good ((0 : Vec n) j) := fun _ => zero
  have mk {d D : ℕ} (q : State d D) := Channels.pack_all good q
  have primary_ok {d D : ℕ} (v : Vec d) (hv : ∀ j, good (v j)) : ∀ j, good ((primary (D:=D) v).pack j) := by
    exact mk _ hv zrow zrow zrow zero zero
  have phase_ok {d D : ℕ} (v : Vec D) (hv : ∀ j, good (v j)) : ∀ j, good ((positional (d:=d) v).pack j) :=
    mk _ zrow hv zrow zrow zero zero
  have const_ok {d D : ℕ} (z : ℝ) (hz : good z) : ∀ j, good ((constant (d:=d) (D:=D) z).pack j) :=
    mk _ zrow zrow zrow zrow zero hz
  have matrix_ok {d D n : ℕ} (rows : Channels (Vec n) d D) := Channels.pack_all (fun v => ∀ j, good (v j)) rows
  have zeroMat {d n : ℕ} : ∀ (i : Fin d) (j : Fin n), good ((0 : Mat d n) i j) := fun _ _ => zero
  have identity {n} : ∀ i j : Fin n, good ((1 : Mat n n) i j) := by
    intro i j; rw [Matrix.one_apply]; split <;> assumption
  have main_ok {d D : ℕ} (A : Mat d d) (h : ∀ i j, good (A i j)) : ∀ i j, good (mainMatrix D A i j) :=
    matrix_ok _ (fun i => primary_ok _ (h i)) zeroMat zeroMat zeroMat zrow zrow
  have hgrid {a} (h : Kind T D p a) :
      (∀ i j, good (a.key i j)) ∧ (∀ i j, good (a.query i j)) ∧ (∀ i j, good (a.value i j)) := by
    cases h with
    | none => exact ⟨zeroMat,zeroMat,zeroMat⟩
    | original h =>
      have gh := (g 0).2.2.2.1 h
      exact ⟨main_ok _ (fun i j => (gh i j).1),main_ok _ (fun i j => (gh i j).2.1),
        main_ok _ (fun i j => (gh i j).2.2)⟩
    | first =>
      exact ⟨identity,matrix_ok _ zeroMat zeroMat zeroMat zeroMat (const_ok _ mag) (const_ok _ nmag),
        matrix_ok _ zeroMat zeroMat (fun i => phase_ok _ (arr i)) zeroMat zrow zrow⟩
    | second a =>
      refine ⟨identity,matrix_ok _ zeroMat zeroMat (fun i => phase_ok _ (fun j => ?_)) zeroMat zrow (const_ok _ nmag),
        matrix_ok _ zeroMat zeroMat zeroMat (fun i => ?_) zrow zrow⟩
      · change good (if j = rotate a i then magnitude p else 0)
        split <;> assumption
      · change ∀ j, good ((if i = a then (constant 1 : State T.width D).pack else 0) j)
        split <;> first | exact const_ok _ one | exact zrow
  have spec {a} (h : Kind T D p a) : a.spec.precision = p ∧ ∀ j, good (a.spec.position j) := by
    cases h with
    | original h => exact log h
    | _ => exact ⟨rfl,fun _ => zero⟩
  have pos (j i) : good (T.position j i) := (g (j+1)).2.1 j (by omega) i
  refine ⟨⟨⟨D,hd⟩,fun i => by simp [core,phaseAt,Nat.add_mod_right]⟩,b,p,trivial,fun w => ?_,
    fun h => spec (head_kind T D p hd h)⟩
  refine ⟨?_,fun j _ => phase_ok _ (arr _),fun s => primary_ok _ ((g 0).2.2.1 s),?_,?_⟩
  · intro a
    apply mk _ _ zrow zrow zrow _ one
    · intro i
      change OnGrid b (T.embed a i + (if a.isNone then T.position 0 else 0) i)
      apply ((g 0).1 a i).add; split <;> first | exact pos 0 i | exact zero
    · change good (if a.isNone then 1 else 0)
      split <;> assumption
  · intro h i j
    obtain ⟨hk,hq,hv⟩ := hgrid (head_kind T D p hd h)
    exact ⟨hk i j,hq i j,hv i j⟩
  · intro l
    have H := layers T D p hd (List.get_mem C.layers l)
    change (∀ i j, good ((C.layers.get l).A i j)) ∧ (∀ i j, good ((C.layers.get l).B i j)) ∧
      ∀ i, good ((C.layers.get l).bias i)
    rcases H with h|h|⟨l',h⟩ <;> rw [h]
    · exact ⟨zeroMat,zeroMat,zrow⟩
    · exact ⟨fun i => mk _ zrow zrow zrow (arr i) neg zero,
        matrix_ok _ (fun j i => pos i.val j) zeroMat zeroMat zeroMat zrow zrow,zrow⟩
    · have h := (g 0).2.2.2.2 l'
      exact ⟨fun u => primary_ok _ (h.1 u), matrix_ok _ h.2.1 zeroMat zeroMat zeroMat zrow zrow,h.2.2⟩

end
end Huang.Routing

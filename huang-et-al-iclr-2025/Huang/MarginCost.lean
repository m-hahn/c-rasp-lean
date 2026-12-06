import Huang.WindowTranslations

/-! A learning problem whose finite models declare, and pay for, their own
margin certificates. Parameter and attention precision are independent. -/
namespace Huang
open WindowFamily Communication
noncomputable section

namespace Margins

def cost (M : Margins) : ℝ := M.η⁻¹ + M.c⁻¹ + M.k

theorem cost_nonneg (M : Margins) : 0 ≤ M.cost :=
  add_nonneg (add_nonneg (inv_nonneg.mpr M.η_pos.le) (inv_nonneg.mpr M.c_pos.le)) (Nat.cast_nonneg _)

/-- The bounds recovered from a regularizer budget. -/
def ofBudget (b : ℕ) : Margins where
  η := ((b:ℝ)+4)⁻¹
  c := ((b:ℝ)+4)⁻¹
  k := b+1
  η_pos := by positivity
  η_le := by rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  c_pos := by positivity
  c_le := by rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  k_pos := by omega

def Weaker (N M : Margins) := N.η ≤ M.η ∧ N.c ≤ M.c ∧ M.k ≤ N.k

theorem budget_weaker {M : Margins} {b : ℕ} (h : M.cost ≤ b) : (ofBudget b).Weaker M := by
  have posη := inv_pos.mpr M.η_pos
  have posc := inv_pos.mpr M.c_pos
  have posk := Nat.cast_nonneg (α:=ℝ) M.k
  unfold cost at h
  have invBound {x : ℝ} (pos : 0 < x) (le : x⁻¹ ≤ b) : ((b:ℝ)+4)⁻¹ ≤ x := by
    rw [← inv_inv x]
    exact inv_anti₀ (inv_pos.mpr pos) (by linarith)
  refine ⟨invBound M.η_pos (by linarith), invBound M.c_pos (by linarith), ?_⟩
  have le : M.k ≤ b := by exact_mod_cast (show (M.k : ℝ) ≤ b by linarith)
  exact le.trans (Nat.le_succ _)

theorem Weaker.decision_le {N M : Margins} (h : N.Weaker M) {m : ℕ} (hm : 0 < m) :
    N.decision m ≤ M.decision m := by
  exact div_le_div₀ M.c_pos.le h.2.1 (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast hm : (1:ℝ) ≤ m) h.2.2)

end Margins

theorem Expr.all_mono {σ : Type} {p q : Expr σ → Prop} (hq : ∀ e, p e → q e) (e : Expr σ) :
    e.All p → e.All q := by
  induction e with
  | input | const => exact hq _
  | add s t hs ht => exact fun h => ⟨hq _ h.1, hs h.2.1, ht h.2.2⟩
  | scale z s hs | step s hs | relu s hs => exact fun h => ⟨hq _ h.1, hs h.2⟩
  | att h k q v hk hq' hv => exact fun a => ⟨hq _ a.1, fun t => hk t (a.2.1 t),
      fun t => hq' t (a.2.2.1 t), hv a.2.2.2⟩

theorem Transformer.ValidThrough.weaken {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]
    {T : Transformer σ} {w M N} (v : T.ValidThrough M w) (h : N.Weaker M) : T.ValidThrough N w := by
  intro l r pos hw x y valid
  obtain ⟨nodes,left,right⟩ := v l r pos hw x y valid
  have dec := h.decision_le pos
  refine ⟨fun s => Expr.all_mono (fun e => ?_) _ (nodes s), fun i t ht => dec.trans (left i t ht),
    fun i t ht => dec.trans (right i t ht)⟩
  cases e <;> try exact id
  case step => exact fun a => ⟨fun i => dec.trans (a.1 i), fun i => dec.trans (a.2 i)⟩
  case att => exact fun a => ⟨fun i j le z => h.1.trans (a.1 i j le z), fun i j z => h.1.trans (a.2.1 i j z),
    fun i j le z => h.1.trans (a.2.2 i j le z)⟩

structure Certified (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] (w : ℕ) where
  margin : Margins
  net : FiniteTransformer σ .separate margin w

variable {σ : Type} [Fintype σ] [LinearOrder σ] [Nonempty σ]

/-- The objective minimized by inference for Theorem 7. The certificate is
part of the candidate, so competitors can use different margin constants. -/
def Certified.regularizer {w : ℕ} (t : Certified σ w) : ℝ :=
  t.net.model.regularizer w t.net.paramBits t.net.attBits + t.margin.cost

/-- Setting both bit charges to zero isolates the structural terms of the
matrix regularizer. Each declared precision then contributes exactly once. -/
theorem Certified.regularizer_eq {w : ℕ} (t : Certified σ w) :
    t.regularizer = t.net.model.regularizer w 0 0 +
      t.net.paramBits + t.net.attBits + t.margin.η⁻¹ + t.margin.c⁻¹ + t.margin.k := by
  simp [Certified.regularizer, Transformer.regularizer, Transformer.fixedCost,
    Transformer.fixedCharges, Margins.cost]
  ring

def certifiedWindows (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] : WindowFamily σ where
  Model := Certified σ
  eval t := t.net.model.eval
  cost t := t.regularizer
  nonneg t := add_nonneg ((windows σ .separate t.margin).nonneg t.net) t.margin.cost_nonneg

theorem Certified.margins_of_cost_le {w b : ℕ} (t : Certified σ w) (le : (certifiedWindows σ).cost t ≤ b) :
    t.net.model.ValidThrough (Margins.ofBudget b) w := by
  apply t.net.margins.weaken (Margins.budget_weaker ?_)
  exact (le_add_of_nonneg_left ((windows σ .separate t.margin).nonneg t.net)).trans le

theorem certified_locality {f : Task σ} (r : (certifiedWindows σ).Run f) (C : ℝ)
    (bound : ∀ n, (certifiedWindows σ).cost (r.model n) ≤ C) :
    ∃ R : ℕ, ∀ (m : Stage) (h : (r.model m).net.model.HeadIndex) (j : ℕ),
      R ≤ j → j < 3*m.val → (r.model m).net.model.raw h j = 0 := by
  classical
  let W := certifiedWindows σ
  let P := ⌈C⌉₊
  let δ : ℝ := ((2:ℝ)^(4*P))⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s,N,hs,gap⟩ := optimum_gap (W.optimum f) C δ hd
    (fun m => (W.optimum_le (r.trained m)).trans (bound m))
  refine ⟨3*N, fun m h j lo hi => ?_⟩
  let t := r.model m
  let u : Certified σ (3*s.val) := ⟨t.margin, t.net.crop (by omega)⟩
  have fit : u ∈ W.Training f s := fun x hx o ho => r.trained m x (by omega) o (by omega)
  have cut := t.net.model.crop_cost_with_lag (r:=3*s.val) t.net.paramBits t.net.attBits h (by omega) hi
  have q : W.cost u + (t.net.model.raw h j)^2 ≤ W.cost t := by
    change t.net.model.regularizer (3*s.val) t.net.paramBits t.net.attBits + t.margin.cost + _ ≤ _ + t.margin.cost
    linarith only [cut]
  have cheap : (t.net.model.raw h j)^2 < δ^2 := by
    linarith only [q, W.optimum_le fit, r.nearMin m, gap m (by omega)]
  change t.net.model.raw h j = 0
  by_contra hn
  have bits : t.net.paramBits ≤ P := by
    exact_mod_cast ((t.net.model.precision_le_cost (3*m.val) t.net.paramBits t.net.attBits).trans
      ((le_add_of_nonneg_right t.margin.cost_nonneg).trans (bound m))).trans (Nat.le_ceil C)
  have lower : δ ≤ |t.net.model.raw h j| := (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4*t.net.paramBits ≤ 4*P by omega))).trans
      ((t.net.model.raw_grid hi t.net.grid h).separated hn)
  have sq := (sq_le_sq₀ hd.le (abs_nonneg _)).mpr lower
  rw [sq_abs] at sq
  exact (not_lt_of_ge sq) cheap

def certifiedDescriptions (σ : Type) [Fintype σ] [LinearOrder σ] [Nonempty σ] : Descriptions σ where
  Code := Transformer σ × Margins
  eval q := q.1.eval 0
  validThrough q k := LimitParameters .separate q.1 ∧ q.1.ValidThrough q.2 k
  restrict le h := ⟨h.1, fun l r pos hw => h.2 l r pos (hw.trans le)⟩

/-- Each representable target supplies its own margin certificate. Near-minimal
models compete across certificates and pay for both numerical precisions. -/
theorem certified_iff_of_translations (f : Task σ)
    (forward : ∀ M, LimitToWindow σ .separate M) (backward : ∀ M, WindowToLimit σ .separate M) :
    (∃ M, Realizable .separate M f) ↔ Nonempty ((certifiedWindows σ).Run f) ∧
      ∀ r : (certifiedWindows σ).Run f, (certifiedWindows σ).Bounded r ∧ (certifiedWindows σ).Generalizes r := by
  classical
  let D := certifiedDescriptions σ
  let W := certifiedWindows σ
  have equiv : (∃ M, Realizable .separate M f) ↔ Expresses D f := by
    constructor
    · rintro ⟨M,T,hp,hv,eq⟩
      exact ⟨(T,M), eq, fun k => ⟨hp,hv k⟩⟩
    · rintro ⟨⟨T,M⟩,eq,hv⟩
      exact ⟨M,T,(hv 0).1,fun k => (hv k).2,eq⟩
  apply equiv.trans
  apply W.theorem7_of_translations D
  · intro express
    obtain ⟨M,T,hp,hv,rfl⟩ := equiv.mpr express
    obtain ⟨C,cost⟩ := forward M T hp hv
    refine ⟨C+M.cost, fun n => ?_⟩
    obtain ⟨t,hc,fit⟩ := cost (3*n.val)
    exact ⟨⟨M,t⟩, fun x hx => fit x (by omega), add_le_add_right hc _⟩
  · intro run bounded
    obtain ⟨C,hC⟩ := bounded
    let B := ⌈C⌉₊
    let M := Margins.ofBudget B
    obtain ⟨R,locality⟩ := certified_locality run C hC
    obtain ⟨period,hp,residues⟩ := Transformer.uniform_product_period (σ:=σ) B
    obtain ⟨b,start,table⟩ := backward M C R period hp
    refine ⟨Finset.univ.image (fun q : Tables σ b => (q.decode,M)), start, fun n hn => ?_⟩
    let t := run.model n
    let net : FiniteTransformer σ .separate M (3*n.val) :=
      { t.net with margins := t.margins_of_cost_le ((hC n).trans (Nat.le_ceil C)) }
    have cost : net.model.regularizer (3*n.val) net.paramBits net.attBits ≤ C :=
      (le_add_of_nonneg_right t.margin.cost_nonneg).trans (hC n)
    obtain ⟨q,hq,valid,fit⟩ := table n hn net cost (locality n) (residues n net (cost.trans (Nat.le_ceil C)))
    exact ⟨(q.decode,M), Finset.mem_image_of_mem _ (Finset.mem_univ q), fit, q.parameters .separate hq, valid⟩

end
end Huang

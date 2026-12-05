import Huang.Protocol

namespace Huang.Communication
noncomputable section

variable {A B : ℕ → Type}

/-- Alice's states depend only on her prefix and the public length.
Bob's exact states may depend on both halves. -/
@[ext] structure Signal (A B : ℕ → Type) where
  left : ∀ n, A n → Fin (half n) → ℝ
  right : ∀ n, A n → B n → Fin (half n) → ℝ

structure Estimate (f : Signal A B) (k : ℕ) where
  sketch : Sketch A
  read : ∀ n, sketch.Msg n → B n → Fin (half n) → ℝ
  error : ∀ n a b i, |read n (sketch.send n a) b i - f.right n a b i| ≤ unitError k n

structure Controlled (f : Signal A B) : Prop where
  bounded : ∃ C : ℕ, (∀ n a i, |f.left n a i| ≤ C) ∧ (∀ n a b i, |f.right n a b i| ≤ C)
  approx : ∀ k, Nonempty (Estimate f k)

namespace Signal

def localInput (l : ∀ n, A n → Fin (half n) → ℝ) (r : ∀ n, B n → Fin (half n) → ℝ) :
    Signal A B := ⟨l, fun n _ => r n⟩

theorem controlled_local {l r} {C : ℕ} (hl : ∀ n a i, |l n a i| ≤ (C : ℝ))
    (hr : ∀ n b i, |r n b i| ≤ (C : ℝ)) : Controlled (localInput (A:=A) (B:=B) l r) :=
  ⟨⟨C, hl, fun n _ => hr n⟩, fun k => ⟨Sketch.empty, fun n _ => r n,
    fun n _ _ _ => by simpa [localInput] using (unitError_pos k n).le⟩⟩

def const (c : ℝ) : Signal A B := localInput (fun _ _ _ => c) (fun _ _ _ => c)

theorem controlled_const (c : ℝ) : Controlled (const (A:=A) (B:=B) c) :=
  controlled_local (C:=⌈|c|⌉₊) (fun _ _ _ => Nat.le_ceil _) (fun _ _ _ => Nat.le_ceil _)

def map (g : ℝ → ℝ) (f : Signal A B) : Signal A B :=
  ⟨fun n a i => g (f.left n a i), fun n a b i => g (f.right n a b i)⟩

theorem controlled_map {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (lip : ∀ x y, |g x - g y| ≤ M * |x-y|) {f : Signal A B} (hf : Controlled f) :
    Controlled (map g f) := by
  obtain ⟨C, hl, hr⟩ := hf.bounded
  have bound {x : ℝ} (hx : |x| ≤ C) : |g x| ≤ (⌈M * C + |g 0|⌉₊ : ℕ) := by
    calc |g x| ≤ |g x-g 0| + |g 0| := by simpa using abs_add_le (g x-g 0) (g 0)
         _ ≤ M * C + |g 0| := by
           apply add_le_add_right
           exact (lip x 0).trans (mul_le_mul_of_nonneg_left (by simpa using hx) hM)
         _ ≤ _ := Nat.le_ceil _
  refine ⟨⟨_, fun n a i => bound (hl n a i), fun n a b i => bound (hr n a b i)⟩, ?_⟩
  intro k
  obtain ⟨t, ht⟩ := shrink M
  obtain ⟨e⟩ := hf.approx (k+t)
  exact ⟨e.sketch, fun n msg b i => g (e.read n msg b i), fun n a b i =>
    (lip _ _).trans ((mul_le_mul_of_nonneg_left (e.error n a b i) hM).trans (ht k n))⟩

def add (f g : Signal A B) : Signal A B :=
  ⟨fun n a i => f.left n a i + g.left n a i,
   fun n a b i => f.right n a b i + g.right n a b i⟩

theorem controlled_add {f g : Signal A B} (hf : Controlled f) (hg : Controlled g) :
    Controlled (add f g) := by
  obtain ⟨C, hl, hr⟩ := hf.bounded
  obtain ⟨D, gl, gr⟩ := hg.bounded
  have bound {x y : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ D) : |x+y| ≤ ((C+D : ℕ) : ℝ) := by
    exact_mod_cast (abs_add_le x y).trans (add_le_add hx hy)
  refine ⟨⟨_, fun n a i => bound (hl n a i) (gl n a i),
    fun n a b i => bound (hr n a b i) (gr n a b i)⟩, ?_⟩
  intro k
  obtain ⟨t, ht⟩ := shrink 2
  obtain ⟨e⟩ := hf.approx (k+t)
  obtain ⟨p⟩ := hg.approx (k+t)
  refine ⟨e.sketch.pair p.sketch, fun n msg b i => e.read n msg.1 b i + p.read n msg.2 b i, ?_⟩
  intro n a b i
  simp only [Sketch.pair, add, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (e.error n a b i) (p.error n a b i)).trans
    (by linarith [ht k n]))

def scale (c : ℝ) := map (A:=A) (B:=B) (c * ·)

theorem controlled_scale (c : ℝ) {f : Signal A B} (hf : Controlled f) :
    Controlled (scale c f) := controlled_map (abs_nonneg c)
      (fun x y => by rw [← mul_sub, abs_mul]) hf

def relu := map (A:=A) (B:=B) (max 0)

theorem controlled_relu {f : Signal A B} (hf : Controlled f) : Controlled (relu f) :=
  controlled_map (M:=1) (by norm_num) (fun x y => by
    simp only [one_mul]
    have h₁ := le_abs_self (x-y)
    have h₂ := neg_abs_le (x-y)
    rw [abs_le]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [max_eq_left, max_eq_right, hx, hy, true_or, or_true] <;> constructor <;> linarith) hf

def step := map (A:=A) (B:=B) (fun x => if 0 < x then 1 else 0)

theorem controlled_step {f : Signal A B} (hf : Controlled f) (p : ℕ)
    (margin : ∀ n a b i, unitError p n < |f.right n a b i|) : Controlled (step f) := by
  have bound (x : ℝ) : |if 0 < x then (1:ℝ) else 0| ≤ (1 : ℕ) := by split <;> norm_num
  refine ⟨⟨1, fun _ _ _ => bound _, fun _ _ _ _ => bound _⟩, ?_⟩
  intro k
  obtain ⟨e⟩ := hf.approx p
  refine ⟨e.sketch, fun n msg b i => if 0 < e.read n msg b i then 1 else 0, ?_⟩
  intro n a b i
  have h := abs_le.mp (e.error n a b i)
  have m := margin n a b i
  have eq : 0 < e.read n (e.sketch.send n a) b i ↔ 0 < f.right n a b i := by
    rcases abs_cases (f.right n a b i) with h | h <;> rw [h.1] at m <;> constructor <;> intro <;> linarith
  simpa [step, map, eq] using (unitError_pos k n).le

end Signal
end
end Huang.Communication

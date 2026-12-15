import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct expansion at the cusp of the absolute value

The pointwise lemmas are unconditional. Energy, moment and probability
bounds on the random fields are explicit hypotheses of the scalar lemmas.
-/
namespace AB.Direct
noncomputable section

/-- Sign with value zero at the origin. -/
def sgn (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

def L (x b : ℝ) : ℝ := |x+b| - |x| - sgn x * b

/-- The error at the cusp is 2-Lipschitz in its increment. -/
theorem cusp_lipschitz (x a b : ℝ) :
    |L x (a+b) - L x a| ≤ 2*|b| := by
  have hsign : |sgn x| ≤ 1 := by
    unfold sgn
    split
    · simp
    · split <;> simp
  have h₁ : abs (|x+(a+b)| - |x+a|) ≤ |b| := by
    simpa only [show x+(a+b)-(x+a) = b by ring] using
      abs_abs_sub_abs_le_abs_sub (x+(a+b)) (x+a)
  have h₂ : |sgn x * b| ≤ |b| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsign (abs_nonneg b)
  unfold L
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2],
    by linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]⟩

theorem no_crossing (x a : ℝ) (h : |a| < |x|) : L x a = 0 := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [abs_of_neg hx] at h
    have he : x+a < 0 := by linarith [le_abs_self a]
    simp only [L, sgn, if_pos hx, abs_of_neg hx, abs_of_neg he]
    ring
  · rw [hx, abs_zero] at h
    exact False.elim (not_lt_of_ge (abs_nonneg a) h)
  · rw [abs_of_pos hx] at h
    have he : 0 < x+a := by linarith [neg_le_abs a]
    simp only [L, sgn, if_neg (not_lt_of_ge hx.le), if_pos hx, abs_of_pos hx, abs_of_pos he]
    ring

theorem outside (x a b : ℝ) (h : |a|+|b| < |x|) : L x (a+b) - L x a = 0 := by
  have h₁ := (abs_add_le a b).trans_lt h
  have h₂ : |a| < |x| := by linarith [abs_nonneg b]
  rw [no_crossing _ _ h₁, no_crossing _ _ h₂, sub_self]

theorem crossing (x a b r : ℝ) (h : |x| ≤ |a|+|b|) :
    |x| ≤ 2*|a| ∨ |x| ≤ r ∨ r/2 ≤ |b| := by
  by_contra! h'
  linarith only [h, h'.1, h'.2.1, h'.2.2]

theorem union_cap (r p : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/16)
    (hp : p ≤ 10000*r + r + 36*r^2) : p ≤ 11000*r := by
  nlinarith [mul_le_mul_of_nonneg_right hr' hr]

/-- From the two weighted energy bounds to the heat operator norm. -/
theorem energy (g f A B : ℝ) (hf : 0 ≤ f) (hB : 0 ≤ B)
    (h : g^4 ≤ A * B) (ha : A ≤ 2*g^2) (hb : B ≤ f^2) :
    g ≤ Real.sqrt 2 * f := by
  have hsq : g^4 ≤ 2*g^2*f^2 :=
    h.trans ((mul_le_mul_of_nonneg_right ha hB).trans
      (mul_le_mul_of_nonneg_left hb (by positivity)))
  by_contra! hg
  have hp : 0 ≤ Real.sqrt 2 * f := by positivity
  have h₁ : 2*f^2 < g^2 := by
    have h₂ : (Real.sqrt 2 * f)^2 < g^2 := by nlinarith
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h₂
  have h₃ : 0 < g^2 := by linarith [sq_nonneg f]
  linarith only [hsq, mul_lt_mul_of_pos_left h₁ h₃]

theorem contraction (r : ℝ) (hr : |r| < 1 / Real.sqrt 2) :
    |r| * Real.sqrt 2 < 1 := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mp hr

private theorem root2_cap : Real.sqrt 2 ≤ 3/2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- d and e denote the norms of u−G and u−G−rY, respectively. -/
theorem perturbation (r d e : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/16) (hd : 0 ≤ d)
    (first : d ≤ Real.sqrt 2*r*(1+d)) (second : e ≤ Real.sqrt 2*r*d) :
    d ≤ 2*r ∧ e ≤ 3*r^2 := by
  have ht := mul_le_mul_of_nonneg_right root2_cap hr
  have h₁ := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ 1+d)
  have h₂ := mul_le_mul_of_nonneg_right hr' hd
  have h₃ : d ≤ 2*r := by linarith only [first, h₁, h₂, hr]
  exact ⟨h₃, by linarith only [second, mul_le_mul_of_nonneg_right ht hd,
    mul_le_mul_of_nonneg_left h₃ hr]⟩

/-- Pointwise splitting for the perturbation inside the heat operator. -/
theorem inside (x a b : ℝ) :
    abs (|x+(a+b)| - |x| - sgn x * a) ≤ |b| + |L x a| := by
  have h₁ : abs (|x+(a+b)| - |x+a|) ≤ |b| := by
    simpa only [show x+(a+b)-(x+a) = b by ring] using
      abs_abs_sub_abs_le_abs_sub (x+(a+b)) (x+a)
  have h₂ := abs_add_le (|x+(a+b)| - |x+a|) (L x a)
  have he : |x+(a+b)| - |x| - sgn x * a = |x+(a+b)| - |x+a| + L x a := by
    unfold L
    ring
  rw [he]
  exact h₂.trans (add_le_add_right h₁ _)

/-- The Cauchy–Schwarz error at the sign change, with t = √r. -/
theorem cusp_error (t e p : ℝ) (ht : 0 ≤ t) (he : 0 ≤ e) (he' : e ≤ 3*t^4)
    (hp : 0 ≤ p) (hp' : p ≤ 11000*t^2) :
    2*e*Real.sqrt p ≤ 1000*t^5 := by
  have h : Real.sqrt p ≤ 105*t := by
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  have h₁ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*e)
  linarith only [h₁, mul_le_mul_of_nonneg_right he' ht,
    (by positivity : 0 ≤ t^5)]

/-- The linear response error controlled by the heat bound, with t = √r. -/
theorem response_error (t e : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (he : 0 ≤ e) (he' : e ≤ 3*t^4) :
    t^2 * Real.sqrt 2 * (e + 5000*t^3) ≤ 10000*t^5 := by
  have ha := mul_le_mul_of_nonneg_left root2_cap (sq_nonneg t)
  have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ e + 5000*t^3)
  linarith only [hb, mul_le_mul_of_nonneg_left he' (sq_nonneg t),
    mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ t^5),
    (by positivity : 0 ≤ t^5)]

#print axioms inside
#print axioms cusp_error
#print axioms response_error
#print axioms cusp_lipschitz
#print axioms no_crossing
#print axioms outside
#print axioms crossing
#print axioms union_cap
#print axioms energy
#print axioms contraction
#print axioms perturbation
end
end AB.Direct

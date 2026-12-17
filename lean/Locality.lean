import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Critical estimates with a common initial charge

We isolate the algebra for two resampled fields, the energy inequality
and the comparison with the equal-rate amplitude. The stochastic bounds
and the passage from the differential equations to moments are inputs.
-/

namespace AB.Locality

/-- The nonnegative terms in the zero-covariance calculation for strictness.
    The third moments have coefficients c and d. -/
theorem weighted_squares (a b ab c d : ℝ) (factor : ab = a*b) :
    c+d-(a+b)*ab = (c-2*a*ab+a^2*b)+(d-2*b*ab+b^2*a) := by
  rw [factor]
  ring

theorem zero_squares (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y*(x-a)^2+x*(y-b)^2 = 0) :
    (x = 0 ∧ y = 0) ∨ (x = a ∧ y = b) := by
  have h₁ : y*(x-a)^2 = 0 := by
    linarith only [h, mul_nonneg hy (sq_nonneg (x-a)), mul_nonneg hx (sq_nonneg (y-b))]
  have h₂ : x*(y-b)^2 = 0 := by linarith only [h, h₁]
  rcases mul_eq_zero.mp h₁ with yz | xa <;> rcases mul_eq_zero.mp h₂ with xz | yb
  · exact Or.inl ⟨xz, yz⟩
  · have := sub_eq_zero.mp (sq_eq_zero_iff.mp yb)
    linarith
  · have := sub_eq_zero.mp (sq_eq_zero_iff.mp xa)
    linarith
  · exact Or.inr ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp xa), sub_eq_zero.mp (sq_eq_zero_iff.mp yb)⟩

/-- The factorization from two independent copies on a finite probability space. -/
theorem product_moment {ι : Type} (s : Finset ι) (w a : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * a j)) = (∑ i ∈ s, w i * a i)^2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Weighted Cauchy for the smaller of two bounds in (U9). The functions
    a, b, f already contain the p-th powers. Only the mixed moment
    of a and b is needed. -/
theorem replicas {ι : Type} (s : Finset ι) (w a b f : ι → ℝ) (m : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hind : ∑ i ∈ s, w i * (a i * b i) = m^2) :
    (∑ i ∈ s, w i * min (a i) (b i) * f i)^2 ≤ m^2 * ∑ i ∈ s, w i * f i^2 := by
  have hmin (i : ι) (hi : i ∈ s) : min (a i) (b i)^2 ≤ a i * b i := by
    rcases le_total (a i) (b i) with h|h
    · rw [min_eq_left h, sq]
      exact mul_le_mul_of_nonneg_left h (ha i hi)
    · rw [min_eq_right h, sq]
      exact mul_le_mul_of_nonneg_right h (hb i hi)
  calc
    _ ≤ (∑ i ∈ s, w i * min (a i) (b i)^2) * ∑ i ∈ s, w i * f i^2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
        (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
        (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
      intro i _
      ring
    _ ≤ _ := by
      rw [← hind]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (hw i hi))
        (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))

/-- The fourth-moment recurrence for independent centered summands.
    V and F denote the variance and fourth moment of each partial sum.
    Inputs v and f are the same quantities for each new summand. -/
theorem fourth_sum (V F v f : ℕ → ℝ) (zeroV : V 0 = 0) (zeroF : F 0 = 0)
    (hv : ∀ i, V (i+1) = V i + v i)
    (hf : ∀ i, F (i+1) = F i + 6*V i*v i + f i) (n : ℕ) :
    F n ≤ 3*(V n)^2 + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [zeroV, zeroF]
  | succ n ih =>
    rw [hv, hf, Finset.sum_range_succ]
    linarith only [ih, sq_nonneg (v n)]

/-- Nonpositive diffusion contribution in (U12). -/
theorem elliptic (x y r : ℝ) (hr : |r| ≤ 1) :
    0 ≤ x^2+2*r*x*y+y^2 := by
  rcases abs_le.mp hr with ⟨h₁, h₂⟩
  linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg (x-y)),
    mul_nonneg (show 0 ≤ 1+r by linarith) (sq_nonneg (x+y))]

/-- Reaction terms in (U12) after multiplication by time.
    Here n = k t n̄ and u = k t ū. -/
theorem reaction (p q n u : ℝ) (hn : |u| ≤ n) :
    -2*n*q^2+2*u*p*q+4*(p^2+q^2) ≤
      4*p^2+2*max (2-n) 0*q^2+2*n*|p*q| := by
  have hu : u*(p*q) ≤ n*|p*q| := calc
    _ ≤ |u*(p*q)| := le_abs_self _
    _ = |u| * |p*q| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  linarith only [hu, mul_le_mul_of_nonneg_right (le_max_left (2-n) 0) (sq_nonneg q)]

/-- Elimination of the fourth moment and charge difference, given
    a strict bound on the resulting coefficient. -/
theorem absorption (m f p a b c d e : ℝ) (hf : 0 ≤ f) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (four : f ≤ d*m) (charge : p ≤ e*m)
    (energy : m^2 ≤ a*p^2+b*f^2+c*p*f)
    (small : a*e^2+b*d^2+c*e*d < 1) : m = 0 := by
  by_contra h
  have hs := mul_lt_mul_of_pos_right small (sq_pos_of_ne_zero h)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp charge 2) ha
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf four 2) hb
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul charge four hf (hp.trans charge)) hc
  linarith only [energy, hs, h₁, h₂, h₃]

/-- Even coefficients of the heat mixture, following the triangle integral. -/
theorem coefficient (j : ℕ) :
    (2*(j:ℝ)+1) * (8/((2*j+1:ℝ)*(2*j+2)*(2*j+4))) =
      2/(((j:ℝ)+1)*(j+2)) := by
  field_simp
  ring

/-- The constant term and first positive term bound every finite truncation. -/
theorem mixture (n : ℕ) (r : ℝ) :
    1 + r^2/3 ≤ ∑ j ∈ Finset.range (n+2), 2*r^(2*j)/(((j:ℝ)+1)*(j+2)) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    norm_num
    linarith
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by ring, Finset.sum_range_succ]
    exact ih.trans (le_add_of_nonneg_right (by
      rw [pow_mul]
      positivity))

/-- A uniform remainder vanishing quadratically in contrast keeps
    the strict gap for all nonzero contrasts in the stated interval. -/
theorem uniform_gap (r σ K C φ delta : ℝ) (hr : r ≠ 0) (hs : 0 < σ) (hk : 0 < K)
    (hphi : 1+r^2/3 ≤ φ) (small : C*σ^2 < K/3)
    (err : |delta - K*σ^2*(φ-1)| ≤ C*σ^4*r^2) : 0 < delta := by
  have h₁ := mul_le_mul_of_nonneg_left hphi (show 0 ≤ K*σ^2 by positivity)
  have h₂ := mul_lt_mul_of_pos_right small (mul_pos (sq_pos_of_pos hs) (sq_pos_of_ne_zero hr))
  linarith only [h₁, h₂, (abs_le.mp err).1]

#print axioms weighted_squares
#print axioms zero_squares
#print axioms product_moment
#print axioms replicas
#print axioms fourth_sum
#print axioms elliptic
#print axioms reaction
#print axioms absorption
#print axioms coefficient
#print axioms mixture
#print axioms uniform_gap
end AB.Locality

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Selected implications from Contact-Content.tex. The estimates on the fields,
restriction of the occupation measures, and their differentiability are inputs.
-/
namespace ContactContent
open Filter
open scoped Topology

/-- The two inequalities in (21), in eventual form, imply the claimed limit
whenever the shifted masses on both sides converge to the same number.
The parameter need not be a sequence. -/
theorem occupation_limit {ι : Type*} {l : Filter ι} (f : ι → ℝ) (a b : ℕ → ℝ)
    (m : ℝ) (ha : Tendsto a atTop (𝓝 m)) (hb : Tendsto b atTop (𝓝 m))
    (lower : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in l, a n - ε ≤ f h)
    (upper : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in l, f h ≤ b n + ε) :
    Tendsto f l (𝓝 m) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hp : 0 < ε / 2 := by linarith
  obtain ⟨n, an, bn⟩ := ((Metric.tendsto_nhds.mp ha _ hp).and
                         (Metric.tendsto_nhds.mp hb _ hp)).exists
  rw [Real.dist_eq, abs_lt] at an bn
  filter_upwards [lower n _ hp, upper n _ hp] with h h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Rigidity of two positive equal logarithmic means at a differentiated point.
The error for any fixed tolerance includes the finite initial segment. -/
theorem density_one (f K : ℝ) (hK : 0 < K)
    (approx : ∀ ε : ℝ, 0 < ε → (f-ε)*K ≤ K ∧ K ≤ (f+ε)*K) : f = 1 := by
  by_contra h
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 := (approx ((1-f)/2) (by linarith)).2
    nlinarith [mul_pos (sub_pos.mpr h1) hK]
  · have h2 := (approx ((f-1)/2) (by linarith)).1
    nlinarith [mul_pos (sub_pos.mpr h1) hK]

theorem comparison_of_means (x y c d : ℕ → ℝ) (p q K : ℝ)
    (hx : Tendsto x atTop (𝓝 K)) (hy : Tendsto y atTop (𝓝 K))
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (lo : ∀ᶠ n in atTop, p*y n + c n ≤ x n)
    (hi : ∀ᶠ n in atTop, x n ≤ q*y n + d n) :
    p*K ≤ K ∧ K ≤ q*K := by
  have L := le_of_tendsto_of_tendsto ((hy.const_mul p).add hc) hx lo
  have H := le_of_tendsto_of_tendsto hx ((hy.const_mul q).add hd) hi
  simpa using And.intro L H

/-- Rule out both classes having a fixed conditional lower bound. -/
theorem class_error (p x y c : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : c ≤ x) (hy : c ≤ y) : c ≤ p*x + (1-p)*y := by
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hx),
     mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hy)]

theorem split_impossible (errors : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (lower : ∀ n, c ≤ errors n) (accurate : Tendsto errors atTop (𝓝 0)) :
    False := by
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp accurate c hc).exists
  rw [Real.dist_eq, sub_zero, abs_lt] at hn
  exact not_lt_of_ge (lower n) hn.2

theorem mass_scaling (α d : ℝ) (hd : d = 3 - α) : d + α - 3 = 0 := by
  linarith

theorem laplace_denominator (g b z : ℝ) (hg : 0 < g) (hb : 0 < b) :
    g*b*((1 + 1/g)*(1 + 1/b) - z/(g*b)) = (1+g)*(1+b)-z := by
  field_simp
  ring

theorem two_scales (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    (1/(g*a))*(1/(g*b))*(2*a)^2 = 4/g^2*(a/b) := by
  field_simp
  ring

theorem radial_integral (d : ℝ) (h : 0 < d) :
    1/d - 1/(d+1) = 1/(d*(d+1)) := by
  field_simp

theorem counted_moment (d α : ℝ) (h : d = 3-α) :
    (3+d)/2+(3-d)/2-3 = 0 ∧ 6-α-2*d = 3-d := by
  constructor <;> linarith


theorem collar_comparison (r y w p M L N : ℝ)
    (hy : 0 ≤ y) (hM : y ≤ M) (hp : 0 ≤ p)
    (hl : -L ≤ w) (hN : M + L ≤ N) :
    -N ≤ (r^2-1)*y + r^2*p + w := by
  nlinarith [mul_nonneg (sq_nonneg r) hy, mul_nonneg (sq_nonneg r) hp]

/-- For (18) the quadratic cap is bounded by one,
its time derivative by one and its negative Laplacian by six. -/
theorem positive_residual (γ c t v : ℝ) (hg : 0 < γ)
    (hc : c ≤ 1) (ht : t ≤ 1) (hv : v ≤ 6) :
    0 ≤ γ - (γ/(7+γ))*(t+v+γ*c) := by
  have hsum : t+v+γ*c ≤ 7+γ := by nlinarith
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ γ/(7+γ) by positivity)
  rw [div_mul_cancel₀ _ (show 7+γ ≠ 0 by positivity)] at h
  linarith

theorem interior_cap (x s : ℝ) (hx : x ≤ 1/4) (hs : -(1/4) ≤ s) :
    9/16 ≤ (1-x)*(1+s) := by
  nlinarith

theorem contraction (γ : ℝ) (hg : 0 < γ) :
    0 < 1-9*γ/(16*(7+γ)) ∧ 1-9*γ/(16*(7+γ)) < 1 := by
  constructor
  · have h : 9*γ/(16*(7+γ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  · have h : 0 < 9*γ/(16*(7+γ)) := by positivity
    linarith

theorem lower_forcing (b c u f η l : ℝ) (hη : η = (c-b)/8)
    (hl : l = (b+c)/2) (hu : u ≤ η) (hf : 0 ≤ f) :
    b+u-f ≤ l-3*η := by linarith

theorem upper_forcing (b c u f η l : ℝ) (hη : η = (c-b)/8)
    (hl : l = (b+c)/2) (hu : 0 ≤ u) (hf : f ≤ η) :
    l+3*η ≤ c+u-f := by linarith

theorem fixed_bracket (a b l η u v : ℝ) (he : 0 ≤ η)
    (ha : a ≤ l-3*η) (hb : l+3*η ≤ b) (hu : |u| ≤ η) (hv : |v| ≤ η) :
    a ≤ l+u ∧ l ≤ b+v := by
  rw [abs_le] at hu hv
  constructor <;> linarith

theorem intensity_ratio (lam X U c : ℝ) (hx : 0 < X) (hc : lam*X = c) :
    lam * U = c * (U/X) := by
  rw [← hc]
  field_simp
  ring

/-- Agreement of the whole logarithmic mean follows from a monotone
interpolation between two bounds with the same limit. -/
theorem interpolate {ι : Type*} {l : Filter ι} (x a b r : ι → ℝ) (K : ℝ)
    (ha : Tendsto a l (𝓝 K)) (hb : Tendsto b l (𝓝 K))
    (hr : Tendsto r l (𝓝 1))
    (h₁ : ∀ᶠ n in l, a n/r n ≤ x n) (h₂ : ∀ᶠ n in l, x n ≤ r n*b n) :
    Tendsto x l (𝓝 K) := by
  have hA : Tendsto (fun n => a n/r n) l (𝓝 K) := by
    simpa using ha.div hr (by norm_num : (1 : ℝ) ≠ 0)
  have hB : Tendsto (fun n => r n*b n) l (𝓝 K) := by
    simpa using hr.mul hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hB h₁ h₂

theorem three_dimensional_risk (r A D : ℝ) (hr : 0 < r) (h : A*D = r^3) :
    (8/r)^3*A*D = 512 := by
  rw [mul_assoc, h]
  field_simp
  ring

#print axioms occupation_limit
#print axioms density_one
#print axioms comparison_of_means
#print axioms class_error
#print axioms split_impossible
#print axioms mass_scaling
#print axioms laplace_denominator
#print axioms two_scales
#print axioms radial_integral
#print axioms counted_moment
#print axioms collar_comparison
#print axioms positive_residual
#print axioms interior_cap
#print axioms contraction
#print axioms lower_forcing
#print axioms upper_forcing
#print axioms fixed_bracket
#print axioms intensity_ratio
#print axioms interpolate
#print axioms three_dimensional_risk

end ContactContent

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite-dimensional implications of Strong-Fluctuations.tex. All
   analytic estimates and particle-limit hypotheses require review. -/
namespace StrongFluctuations

theorem minority_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2*min a b)^2 ≤ 4*a*b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    nlinarith only [mul_le_mul_of_nonneg_left h ha]
  · rw [min_eq_right h]
    nlinarith only [mul_le_mul_of_nonneg_right h hb]

theorem total_split (a b : ℝ) : a+b = |a-b|+2*min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem scalar_flux (K a b : ℝ) :
    K*a-b = ((K+1)/2)*(a-b)+((K-1)/2)*(a+b) := by
  ring

/-- Secants for two pairs. Repeated arguments are allowed. -/
theorem secant_variation {a b c d g h : ℝ}
    (hg : g*(a-b)=|a|-|b|) (hh : h*(c-d)=|c|-|d|) (hh' : |h| ≤ 1) :
    |g-h| * |a-b| ≤ 2*(|a-c|+|b-d|) := by
  have he : (g-h)*(a-b) = ((|a|-|c|)-(|b|-|d|))-h*((a-c)-(b-d)) := by
    linarith only [hg,hh]
  rw [← abs_mul,he]
  have h₁ := abs_sub (|a|-|c|) (|b|-|d|)
  have h₂ := abs_sub (a-c) (b-d)
  have h₃ : |h*((a-c)-(b-d))| ≤ |a-c|+|b-d| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hh' (abs_nonneg _)).trans (by simpa using h₂)
  linarith only [abs_sub ((|a|-|c|)-(|b|-|d|)) (h*((a-c)-(b-d))),
    h₁, h₃, abs_abs_sub_abs_le a c, abs_abs_sub_abs_le b d]

theorem gain_kept {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    1/2 ≤ (1/2+x)*(1-x) := by
  linarith only [mul_nonneg hx (sub_nonneg.mpr hy)]

theorem exponent_margin :
    (1:ℝ)/10^8 ≤ (1/10^6)/96 ∧
    (1:ℝ)/2+1/48=25/48 ∧ (1:ℝ)/24+(23/24)/2=25/48 := by
  norm_num

theorem adjoint_gap {r : ℝ} (hr : r ≤ 1/5) : 2/25 ≤ 1-46/10*r := by
  linarith

theorem weighted_adjoint {r N F : ℝ} (hr : r ≤ 1/5) (hn : 0 ≤ N)
    (hf : 0 ≤ F) (h : N ≤ F+r*(46/10)*N) :
    (2+46/10)*N ≤ 83*F := by
  linarith only [h, mul_le_mul_of_nonneg_right hr hn, hf]

theorem remove_tilt (s : ℝ) :
    -s^2/2048+s/512 ≤ -s^2/4096+1/256 := by
  nlinarith only [sq_nonneg (s-4)]

theorem primitive_spectrum :
    ((22:ℝ)/7)^2*((6*10^7)^4/2+2*(9*10^12)^2) < 10^32 := by
  norm_num

theorem recent_multiplier {r : ℝ} (hr : r ≤ 1/5) :
    r*(1+(64/10)/2) ≤ 84/100 ∧ (64/10:ℝ)^2=8192/200 := by
  constructor
  · linarith
  · norm_num

theorem early_multiplier {r l : ℝ} (hr : r ≤ 1/5) (hl : 0 ≤ l)
    (hl' : l ≤ 2/10^18) :
    2*r*10^16*l ≤ 1/100 := by
  linarith only [mul_le_mul_of_nonneg_right hr hl, hl']

theorem cauchy_rate {P Y E B H : ℝ} (hh : 0 ≤ H) (he : E ≤ 3/2*H)
    (hb : B ≤ P+H) (hy : Y ≤ P+E)
    (hp : P ≤ 84/100*Y + 1/100*B) : P ≤ 10*H := by
  linarith

theorem unique_scalar {P : ℝ} (hn : 0 ≤ P)
    (h : P ≤ (84/100+1/100)*P) : P = 0 := by
  linarith

end StrongFluctuations

#print axioms StrongFluctuations.minority_square
#print axioms StrongFluctuations.total_split
#print axioms StrongFluctuations.scalar_flux
#print axioms StrongFluctuations.secant_variation
#print axioms StrongFluctuations.gain_kept
#print axioms StrongFluctuations.exponent_margin
#print axioms StrongFluctuations.adjoint_gap
#print axioms StrongFluctuations.weighted_adjoint
#print axioms StrongFluctuations.remove_tilt
#print axioms StrongFluctuations.primitive_spectrum
#print axioms StrongFluctuations.recent_multiplier
#print axioms StrongFluctuations.early_multiplier
#print axioms StrongFluctuations.cauchy_rate
#print axioms StrongFluctuations.unique_scalar

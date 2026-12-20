import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar implications of Pulse-Response.tex.
   Space-time estimates, measurability, compactness and diffusion remain analytic. -/
namespace PulseResponse

theorem split_forcing (b c p q y z : ℝ) :
    (b*p+y)-(c*q+z) = b*(p-q)+(b-c)*q+(y-z) := by ring

theorem box_count (u : ℝ) : 3*u-1-2*u = -(1-u) := by ring

theorem cover_time {a s v : ℝ} (h : v*s ≤ 2*a) (k : 1/32 ≤ v) (hs : 0 ≤ s) :
    s ≤ 64*a := by
  linarith only [h, mul_le_mul_of_nonneg_right k hs]

theorem centered_power {y : ℝ} (h : y ≤ 1/8) : 5+8*(-1+2*y) ≤ -1 := by
  linarith

theorem weighted_loss {y : ℝ} (h : y ≤ 1/8) : 8*(2+2*y) ≤ 18 := by
  linarith

theorem forcing_loss {y : ℝ} (h : y ≤ 1/8) (j : ℝ) :
    8*(1+2*y)+j ≤ 18+j := by linarith

theorem early_decay {y : ℝ} (h : y ≤ 1/8) : 3/8 ≤ 1/2-y := by
  linarith

theorem exponent_interpolation (u y : ℝ) :
    u*(1-y)+(1-u)*(-y) = u-y := by ring

theorem two_moment_absorb {x y r : ℝ} (hx : 0 ≤ x) (hr : r ≤ 1/2)
    (h : x ≤ y+r*x) : x ≤ 2*y := by
  linarith only [h, mul_le_mul_of_nonneg_right hr hx]

theorem remove_tail {d r x m : ℝ} (h : x ≤ d+r*m)
    (hk : r*m ≤ x/2) : x ≤ 2*d := by linarith

theorem early_normalization {w r x d : ℝ} (hr : w*x ≥ d/2) (hd : d*r = 1)
    (hp : 0 ≤ r) : 1/2 ≤ (w*r)*x := by
  linarith only [mul_le_mul_of_nonneg_right hr hp, hd]

theorem dual_exponent (t : ℝ) :
    (1-t)+(1/2+t) = 1+1/2 := by ring

theorem kernel_integrability {t : ℝ} (h : t < 1/3) :
    2*t < 1-t := by linarith

theorem balance_scales {e b u : ℝ} (h : (e+b)*u = 1) :
    e*u = 1-b*u := by linarith

theorem sum_step {s r a c : ℝ} (hs : s ≤ c) (hr : 0 ≤ r)
    (hc : a+r*c ≤ c) : a+r*s ≤ c := by
  linarith only [mul_le_mul_of_nonneg_left hs hr, hc]

theorem pulse_kernel (x y : ℝ) :
    (x+y)^2*(x^2+y^2)-8*x^2*y^2 = (x-y)^2*(x^2+4*x*y+y^2) := by ring

theorem pulse_width (b k a u t : ℝ) :
    (b*t+(k-b)*u)-(b*t+(k-b)*a) = (k-b)*(u-a) := by ring

theorem gaussian_limit (x : ℝ) :
    (x^2+4*x*x+x^2)*(2*x)^4 = 6*(4*x^2*x^2*(x+x)^2) := by ring

#print axioms split_forcing
#print axioms box_count
#print axioms cover_time
#print axioms centered_power
#print axioms weighted_loss
#print axioms forcing_loss
#print axioms early_decay
#print axioms exponent_interpolation
#print axioms two_moment_absorb
#print axioms remove_tail
#print axioms early_normalization
#print axioms dual_exponent
#print axioms kernel_integrability
#print axioms balance_scales
#print axioms sum_step
#print axioms pulse_kernel
#print axioms pulse_width
#print axioms gaussian_limit

end PulseResponse

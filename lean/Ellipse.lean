import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Complex denominator bounds for the two slices

The formula for the polynomial qD uses the coefficients verified by
AB.ellipse in KernelAlgebra.lean. The hypotheses on the complex argument
are the geometric inequalities checked by interval arithmetic.
-/

noncomputable section
namespace Ellipse

def d₀ (i k x : ℂ) := 1+(i+k)*x
def d₁ (i j k x : ℂ) := j*d₀ i k x + x*(1+i*x)+ k*(1+i*x*(1-x))
def d₂ (i j k x : ℂ) := j*x*(1+i*x+k)
def qD (i j k x y : ℂ) := d₀ i k x + d₁ i j k x*y + d₂ i j k x*y^2

/-- Identify qD with the original denominator after one power of q. -/
theorem denominator (i j k x y : ℂ) (hq : 1 + x*y ≠ 0) :
    let q := 1+x*y
    let U := (1-x)/q
    let V := (1+y)/q
    q * ((1+i*x)*(1+j*y)+k*(x*V*(1+j*y)+y*U*(1+i*x))) = qD i j k x y := by
  intro q U V
  have hU : q*U = 1-x := mul_div_cancel₀ _ hq
  have hV : q*V = 1+y := mul_div_cancel₀ _ hq
  calc
    _ = q*(1+i*x)*(1+j*y)+k*(x*(q*V)*(1+j*y)+y*(q*U)*(1+i*x)) := by ring
    _ = _ := by rw [hU,hV]; unfold q qD d₁ d₂ d₀; ring

/-- A complex first argument and a real second argument. -/
theorem complexFirst (i j k : ℝ) (x : ℂ) (y : ℝ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hm : i+k ≤ 127) (hn : j+k ≤ 32) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hx : -0.0035 ≤ x.re) (hx₂ : -0.0022 ≤ (x^2).re)
    (hd : -0.0035 ≤ (x-x^2).re) :
    0.272 ≤ (qD i j k x y).re := by
  have h₀ : 0.555 ≤ (d₀ i k x).re := by
    simp only [d₀, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, add_zero, zero_mul, sub_zero]
    linarith only [hm, mul_le_mul_of_nonneg_left hx (add_nonneg hi hk)]
  have h₁ : 0.555*j-0.283 ≤ (d₁ i j k x).re := by
    have heq : d₁ i j k x =
        j*d₀ i k x + (x + i*x^2) + k*(1+i*(x-x^2)) := by unfold d₁; ring
    have hpart : 0 ≤ 1+i*(x-x^2).re := by
      linarith only [hm, hk, mul_le_mul_of_nonneg_left hd hi]
    rw [heq]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith only [hm, hk, hx, mul_le_mul_of_nonneg_left hx₂ hi,
      mul_nonneg hk hpart, mul_le_mul_of_nonneg_left h₀ hj]
  have h₂ : -0.325*j ≤ (d₂ i j k x).re := by
    have heq : d₂ i j k x = j*(x+i*x^2+k*x) := by unfold d₂; ring
    rw [heq]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_comm (-0.325)]
    apply mul_le_mul_of_nonneg_left _ hj
    linarith only [hm, hn, hj, hx, mul_le_mul_of_nonneg_left hx₂ hi,
      mul_le_mul_of_nonneg_left hx hk]
  unfold qD
  rw [← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  have hy₂ : y^2 ≤ y := by nlinarith
  linarith only [h₀, mul_le_mul_of_nonneg_right h₁ hy,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg y), hy',
    mul_le_mul_of_nonneg_left hy₂ hj, mul_nonneg hj hy]

/-- A real first argument and a complex second argument. -/
theorem complexSecond (i j k x : ℝ) (y : ℂ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hn : j+k ≤ 32)
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : -0.011 ≤ y.re) (hy₂ : -0.011 ≤ (y^2).re) :
    0.285 ≤ (qD i j k x y).re := by
  let a := 1+(i+k)*x
  let b := j*a + x*(1+i*x)+k*(1+i*x*(1-x))
  let c := j*x*(1+i*x+k)
  have ha : 1 ≤ a := by unfold a; exact le_add_of_nonneg_right (by positivity)
  have ha' : 0 ≤ a := by linarith only [ha]
  have hx0 : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ : x*(1+i*x) ≤ a := by
    unfold a
    linarith only [mul_nonneg hx0 (show 0 ≤ 1+i*x by positivity), mul_nonneg hk hx]
  have h₂ : 1+i*x*(1-x) ≤ a := by
    unfold a
    linarith only [mul_nonneg hi (sq_nonneg x), mul_nonneg hk hx]
  have h₃ : x*(1+i*x+k) ≤ a := by
    unfold a
    linarith only [mul_nonneg hx0 (show 0 ≤ 1+i*x by positivity)]
  have hb' : b ≤ 33*a := by
    unfold b
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hk, mul_le_mul_of_nonneg_right hn ha']
  have hc' : c ≤ 32*a := by
    unfold c
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ hj).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hk, hn]) ha')
  have heq : qD i j k x y = a + b*y + c*y^2 := by
    unfold qD d₁ d₂ d₀ b c a
    push_cast
    all_goals rfl
  rw [heq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [ha, hb', hc', mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_left hy₂ hc]

#print axioms denominator
#print axioms complexFirst
#print axioms complexSecond

end Ellipse

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Algebraic parts of Equal-Interface.lean's companion note.
   The field equations, comparison, conditional Gaussian laws, limit
   operations and interval integration are outside these statements. -/
namespace EqualInterface

theorem reaction_mass (a b : ℝ) :
    (a+b)^2-(a-b)^2 = 4*a*b := by ring

theorem positive_charge {a b : ℝ} (h : b ≤ a) :
    a+b-|a-b| = 2*b := by
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem negative_charge {a b : ℝ} (h : a ≤ b) :
    a+b-|a-b| = 2*a := by
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem ode_difference (x a b : ℝ) :
    x*a+a^2/2 - (x*b+b^2/2) = (x+(a+b)/2)*(a-b) := by ring

theorem lower_height {q : ℝ} (hp : 0 < q)
    (h : 1 ≤ q*((3+q)/4)) : 1 ≤ q := by
  by_contra! hl
  nlinarith only [h, mul_pos (sub_pos.mpr hl) (show 0 < 4+q by linarith)]

theorem derivative_bound {x q t w : ℝ} (hq : 0 ≤ q)
    (hb : x+q/2 ≤ 1+t) (hd : t*q ≤ -x*w) :
    x*q+q^2/2 ≤ q-x*w := by
  linarith only [mul_le_mul_of_nonneg_right hb hq, hd]

theorem profile_equation (x q : ℝ) :
    ((x+q)^2-x^2)/2 = x*q+q^2/2 := by ring

theorem product_profile (z H H₁ H₂ H₃ : ℝ)
    (h : H^2-z^2 = 2*H₂) (h' : H*H₁-z = H₃) :
    H*(H-z*H₁) = 2*H₂-z*H₃ := by
  rw [← h, ← h']
  ring

theorem profile_residual (a b c d z H H₁ H₂ : ℝ) (h : H^2-z^2 = 2*H₂) :
    d*b*H + d*H₁*(-z*b+2*a-2*z*c)
    -d*H₂*(d-2*z*a+z^2*c) - 2*d*H₁*(a-z*c)
    + ((d*H)^2-(d*z)^2)/2 =
    d*(b*(H-z*H₁)+2*a*z*H₂-z^2*c*H₂) := by
  have he := congrArg (fun t : ℝ => d^2*t) h
  dsimp only at he
  linarith only [he]

theorem first_source (z H₂ : ℝ) :
    (-2/5 : ℝ)*(3*z*H₂ - 2*(-z*H₂)) = -2*z*H₂ := by ring

theorem directional_derivative (r t p b : ℝ) :
    2/3*(t*r+2*(p-b))-4/9*b = 2/3*t*r+4/3*p-16/9*b := by ring

theorem second_residual (T V u v : ℝ) :
    ((V+v)^2-(T+u)^2)/2 - (V^2-T^2)/2 + T*u = V*v+(v^2-u^2)/2 := by ring

theorem cubic_barrier {p s h : ℝ} (hp : 0 ≤ p)
    (hs : s ≤ p) (hh : 200 ≤ h*p) :
    149*p^2 ≤ -27*p^2-24*s*p+h*p^3 := by
  linarith only [mul_le_mul_of_nonneg_right hs hp,
    mul_le_mul_of_nonneg_right hh (sq_nonneg p)]

theorem averaged_source (z J h k : ℝ) :
    let f := -2/5*z*J
    let g := -2/5*(J-z^2*h)
    let l := 2/5*(3*z*h+z^2*k)
    5/6*J+5/24*z^2*h-1/12*(2*z*l+2*g+f^2/2)-5/12*g =
        16/15*J-9/40*z^2*h-1/15*z^3*k-1/150*z^2*J^2 := by
  dsimp only
  ring

theorem derivative_inverse (z J h k : ℝ) :
    3*z^3*k-z^2*((2*h-z*k)-J^2)-6*z^2*(-h-z*k)-6*z*(-z*h) =
      10*z^3*k+10*z^2*h+z^2*J^2 := by ring

theorem second_inverse (z J h k : ℝ) :
    143/140*J-19/840*(7*z^2*h-2*J)-1/150*(10*z^3*k+10*z^2*h+z^2*J^2) =
      16/15*J-9/40*z^2*h-1/15*z^3*k-1/150*z^2*J^2 := by ring

theorem integral_reduction (D Q : ℝ) :
    143/140*D-19/840*(4*Q)-1/150*(-3*(4*Q))+1/15*(4*Q)-7/12*Q =
      143/140*D-229/700*Q := by ring

theorem second_positive {D Q I : ℝ} (hp : 0 < I)
    (hd : 2*I/3 ≤ D) (hq : Q ≤ 2*I) :
    0 < 143/140*D-229/700*Q ∧ 2/75*I ≤ 143/140*D-229/700*Q := by
  constructor <;> linarith

theorem complex_disk :
    (2+2/8+(17*3+9/2)/128 : ℝ) < 3 ∧
    (2+2/8+(20*5+3+17*9)/128 : ℝ) < 5 ∧
    (2+(17*3+9/2)/8 : ℝ) < 9 := by norm_num

theorem second_tail_factor :
    (2*(1+3*3) : ℝ) ≤ 200*(31/256) := by norm_num

#print axioms reaction_mass
#print axioms positive_charge
#print axioms negative_charge
#print axioms ode_difference
#print axioms lower_height
#print axioms derivative_bound
#print axioms profile_equation
#print axioms product_profile
#print axioms profile_residual
#print axioms first_source
#print axioms directional_derivative
#print axioms second_residual
#print axioms cubic_barrier
#print axioms averaged_source
#print axioms derivative_inverse
#print axioms second_inverse
#print axioms integral_reduction
#print axioms second_positive
#print axioms complex_disk
#print axioms second_tail_factor

end EqualInterface

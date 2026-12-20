import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Algebra and scalar implications of Strong-Curvature.tex.
   The common-noise limit, series identities, Gaussian estimates and
   quadrature enclosures remain separate mathematical inputs. -/
namespace StrongCurvature

theorem normalized_flux {K r : ℝ} (hk : (1-r)*K = 1+r) (p n : ℝ) :
    (1-r)*(K*p-n) = (p-n)+r*(p+n) := by
  linarith only [congrArg (fun x => x*p) hk]

theorem tangent {s : ℝ} (hs : |s| ≤ 1) (x : ℝ) : s*x ≤ |x| := by
  calc
    s*x ≤ |s*x| := le_abs_self _
    _ = |s| * |x| := abs_mul _ _
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ = |x| := one_mul _

theorem crossing_nonnegative {s x : ℝ} (hs : |s| ≤ 1) (hx : s*x = |x|) (b : ℝ) :
    0 ≤ |x+b|-|x|-s*b := by
  linarith only [tangent hs (x+b), hx]

theorem crossing_lipschitz {s : ℝ} (hs : |s| ≤ 1) (x b c : ℝ) :
    |(|x+b|-|x|-s*b)-(|x+c|-|x|-s*c)| ≤ 2*|b-c| := by
  have h : |s*(b-c)| ≤ |b-c| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right hs (abs_nonneg (b-c))
  have g := abs_abs_sub_abs_le (x+b) (x+c)
  rw [show x+b-(x+c) = b-c by ring] at g
  rw [show |x+b|-|x|-s*b-(|x+c|-|x|-s*c) = (|x+b|-|x+c|)-s*(b-c) by ring]
  linarith only [g, h, abs_sub (|x+b|-|x+c|) (s*(b-c))]

theorem tilted_test {s t x b g : ℝ} (ht : |t| ≤ 1)
    (hg : g ≤ 1) (hx : s*x = |x|) :
    s*b+(1-g)*(t-s)*(x+b)+g*(|x+b|-|x|-s*b) ≤ |x+b|-|x| := by
  linarith only [mul_le_mul_of_nonneg_left (tangent ht (x+b)) (sub_nonneg.mpr hg),
    hx, congrArg (fun z => g*z) hx]

theorem absorb_early {D E r l f : ℝ} (hd : D ≤ 66/100*r+E)
    (he : E ≤ l*D+f) (hl : l < 1)
    (gap : 66/100*r+f ≤ (1-l)*(67/100*r)) :
    D ≤ 67/100*r := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  linarith only [hd,he,gap]

theorem conditional_trial (y z : ℝ) :
    z*y-z^2/2 ≤ y^2/2 := by
  linarith only [sq_nonneg (y-z)]

theorem weighted_product (x y a b : ℝ) :
    2*x*y*a*b ≤ x^2*b^2+y^2*a^2 := by
  linarith only [sq_nonneg (x*b-y*a)]

theorem odd_multiplier {a L : ℝ} (ha : 0 ≤ a) (hl : 11/6 ≤ L) :
    (1-a)*(1+3*a/2+3*a^2+3*a^3*(L-11/6))
      ≤ 1+a/2+3*a^2/2+3*a^3*L := by
  have h3 := pow_nonneg ha 3
  have h4 := pow_nonneg ha 4
  linarith only [h3, mul_le_mul_of_nonneg_left hl h4]

theorem variance_subtract {I J a c : ℝ} (hb : 1-I ≤ a) (hc : J-I ≤ c) :
    J-I^2 ≤ a+c := by
  linarith only [hb,hc,sq_nonneg (1-I)]

theorem radial_square (q : ℝ) :
    (q+2)*(10+8*q)^2 = 200+420*q+288*q^2+64*q^3 := by ring

theorem response_upper {J w v A : ℝ} (hA : A ≤ J+(w-v)/2)
    (hj : J ≤ 285138/1000000) (hw : w ≤ 25633/100000) (hv : 18773/100000 ≤ v) :
    A < 31944/100000 := by
  linarith only [hA,hj,hw,hv]

theorem covariance_shape {x y U V : ℝ} (h1 : (1+x*y)*U=1-x)
    (h2 : (1+x*y)*V=1+y) (hq : 0<1+x*y) :
    U=1-x*V ∧ V=1+y*U := by
  constructor
  · apply mul_left_cancel₀ (ne_of_gt hq)
    linarith only [h1, congrArg (fun z => x*z) h2]
  · apply mul_left_cancel₀ (ne_of_gt hq)
    linarith only [h2, congrArg (fun z => y*z) h1]

theorem covariance_product {x y U V : ℝ} (h1 : U=1-x*V)
    (h2 : V=1+y*U) :
    (1+x*y)*U*V=U+V-1 := by
  linarith only [congrArg (fun z => z*(V-1)) h1, congrArg (fun z => x*V*z) h2]

theorem mixed_coefficient {x y U V : ℝ} (h1 : U=1-x*V)
    (h2 : V=1+y*U) (m n k : ℝ) :
    (m-k)*(n-k)+k*((m-k)*U+(n-k)*V)
      = m*n+k*(n*y*U-m*x*V)-k^2*(1+x*y)*U*V := by
  linarith only [congrArg (fun z => m*k*z) h1, congrArg (fun z => n*k*z) h2,
    congrArg (fun z => k^2*z) (covariance_product h1 h2)]

theorem mixed_denominator {x y U V : ℝ} (h1 : U=1-x*V)
    (h2 : V=1+y*U) (i j k : ℝ) :
    (1+i*x)*(1+j*y)+k*(x*V*(1+j*y)+y*U*(1+i*x)) =
       1+(i+k)*x+(j+k)*y+x*y*(i*j+k*(i*U+j*V)+k*(U-V)) := by
  linarith only [congrArg (fun z => k*y*z) h1, congrArg (fun z => k*x*z) h2]

theorem paired_determinant (i j k U V : ℝ) :
    (i+k*V)*(j+k*U)=i*j+k*(i*U+j*V)+k^2*U*V := by ring

theorem heat_mixed_derivative (D K H : ℝ) :
    6*(D*K+H)-2*D*K=2*(2*D*K+3*H) := by ring

theorem tensor_error {B b : ℝ} (h : |B-b| ≤ 348/100000+1/100000)
    (hl : -(48917/1000000) < b) (hu : b < -(48916/1000000)) :
    -(5245/100000) < B ∧ B < -(453/10000) := by
  have hx := abs_le.mp h
  constructor <;> linarith only [hx.1,hx.2,hl,hu]

theorem curvature_interval {A B G : ℝ} (hg : 30339/100000 < G)
    (hl : G ≤ A) (hu : A < 31944/100000)
    (hb : -(5245/100000) < B ∧ B < -(453/10000)) :
    2509/10000 < G+B ∧ 2509/10000 < A+B ∧ A+B < 2742/10000 := by
  constructor
  · linarith only [hg,hb.1]
  constructor
  · linarith only [hg,hl,hb.1]
  · linarith only [hu,hb.2]

theorem one_step_gap {r actual gaussian : ℝ}
    (hr : 0 < r) (hu : r ≤ 1/1000000)
    (ha : (2509/10000-65/100000)*r^2 ≤ actual-1)
    (hg : gaussian ≤ 1+r^2/4+r^4) :
    r^2/5000 < actual-gaussian := by
  have hsq : r^2 < 1/20000 := by nlinarith
  linarith only [ha,hg,mul_lt_mul_of_pos_left hsq (pow_pos hr 2)]

theorem sine_test {r a b f : ℝ} (hr : 0 < r)
    (hl : 51/10000*r ≤ a) (he : b ≤ r/100000)
    (hf : a-b ≤ f) : r/200 < f := by
  linarith only [hr,hl,he,hf]

end StrongCurvature

#print axioms StrongCurvature.normalized_flux
#print axioms StrongCurvature.tangent
#print axioms StrongCurvature.crossing_nonnegative
#print axioms StrongCurvature.crossing_lipschitz
#print axioms StrongCurvature.tilted_test
#print axioms StrongCurvature.absorb_early
#print axioms StrongCurvature.conditional_trial
#print axioms StrongCurvature.weighted_product
#print axioms StrongCurvature.odd_multiplier
#print axioms StrongCurvature.variance_subtract
#print axioms StrongCurvature.radial_square
#print axioms StrongCurvature.response_upper
#print axioms StrongCurvature.covariance_shape
#print axioms StrongCurvature.covariance_product
#print axioms StrongCurvature.mixed_coefficient
#print axioms StrongCurvature.mixed_denominator
#print axioms StrongCurvature.paired_determinant
#print axioms StrongCurvature.heat_mixed_derivative
#print axioms StrongCurvature.tensor_error
#print axioms StrongCurvature.curvature_interval
#print axioms StrongCurvature.one_step_gap
#print axioms StrongCurvature.sine_test

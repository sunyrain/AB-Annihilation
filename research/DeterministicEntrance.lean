import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar steps in Deterministic-Entrance.tex.
   The stochastic estimates and passage to limiting measures are separate. -/
namespace DeterministicEntrance

theorem charge_difference (a b a' b' w t : ℝ) :
    (a-b-w)-(a'-b'-(w+t))=t-((a'-a)+(b-b')) := by ring

theorem newton_bound (c a d e f t : ℝ)
    (h : a+c=t+d-e) (ha : 0 ≤ a) (hd : d ≤ f) (he : 0 ≤ e) :
    c ≤ f+t := by linarith

theorem scaled_mass (s c k : ℝ) (hs : 0 < s)
    (hc : c/s ≤ k*s) : c ≤ k*s^2 := by
  linarith [(div_le_iff₀ hs).mp hc]

theorem positive_flux (l y w : ℝ) (h : w ≤ -l+y) (hy : y ≤ l/2) :
    w ≤ -l/2 := by linarith

theorem survival_log (u v m f : ℝ) (h : v=u+m+f) :
    u-v+m = -f := by linarith

theorem survival_translation (u v u' v' a a' m f r s : ℝ)
    (h : v=u+a-m-f) (h' : v'=u'+a'-m-(f+r-s)) :
    v'-v+r-a' = u'-u+s-a := by linarith

theorem survival_error (x y z : ℝ) :
    z*y-x=(z-1)*y-(x-y) := by ring

theorem survival_upper (x y z e : ℝ) (hy : 0 ≤ y)
    (h : y ≤ x) (hz : z ≤ 1+e) (he : 0 ≤ e) :
    z*y-x ≤ e*x := by
  linarith [mul_le_mul_of_nonneg_right hz hy, mul_le_mul_of_nonneg_left h he]

theorem survival_lower (x y z : ℝ) (hy : 0 ≤ y) (hz : 1 ≤ z) :
    -(x-y) ≤ z*y-x := by linarith [mul_le_mul_of_nonneg_right hz hy]

theorem gaussian_ratio (z a h : ℝ) :
    -((z+a+h)^2)/2+(z+h)^2/2 = -a*z-a^2/2-a*h := by ring

theorem gaussian_condition (z h : ℝ) :
    -(z+h)^2/2 + z^2/2 = -z*h-h^2/2 := by ring

theorem association (a b x y p q : ℝ) :
    (p+q)*(p*a*x+q*b*y)-(p*a+q*b)*(p*x+q*y)=p*q*(b-a)*(y-x) := by ring

theorem decreasing_test (a b x y p q : ℝ) (hab : a ≤ b) (hyx : y ≤ x)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q)*(p*a*x+q*b*y) ≤ (p*a+q*b)*(p*x+q*y) := by
  have h := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hp hq) (sub_nonneg.mpr hab)) (sub_nonpos.mpr hyx)
  linarith [association a b x y p q]

theorem tilt_split (p h d e : ℝ) :
    ((p*h)*(d+e)+(d+e)^2/2) -
      (((h+d)^2-h^2)/2+((h+e)^2-h^2)/2) =
      d*e+(p-1)*h*(d+e) := by ring

theorem cross_variance (h a b : ℝ) :
    (a-h)*(b-h) = a*b-h^2-h*(a-h)-h*(b-h) := by ring

theorem heat_interpolation (q : ℝ) :
    q^2-1=(q-1)*(q+1) := by ring

theorem integrability (q k : ℝ) (hq : 2 < q) (hk : 2+k < (2-k)*q) :
    k/(2*(q-1)) < 1/(q+1) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < 2*(q-1)) (by linarith : 0 < q+1)).mpr
  linarith

theorem truncation_mass (m e x y : ℝ) (h : m ≤ x+y) (hx : x ≤ e)
    (hy : y ≤ m/2) : m ≤ 2*e := by linarith

theorem deterministic_factor (l k f u : ℝ) :
    l-u-f = ((1+k/2)*l-u)+(-k*l/2-f) := by ring

theorem centered_charge (a m w u c : ℝ) (h : c=m-u) :
    a-u-w-c=a-m-w := by linarith

theorem centered_heat (b m u c : ℝ) (h : c=m-u) :
    b-u-c=b-m := by linarith

theorem energy_decreases (e f g b : ℝ) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (h : (e-f)/2 = -(g+b)) : e ≤ f := by linarith

theorem energy_split (x y d : ℝ) :
    2*(x-y)^2+2*(y-d)^2-(x-d)^2=(x-2*y+d)^2 := by ring

theorem centered_error (x y d : ℝ) :
    (x-y+d)^2=(x-y)^2+d^2+2*d*(x-y) := by ring

theorem far_dissipation (a z y b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hh : a/2 ≤ z) (hl : b ≤ 1-y) :
    (a/2)*b ≤ z*(1-y) := by
  exact mul_le_mul hh hl hb.le (by linarith)

theorem far_dissipation_negative (a z y b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hh : z ≤ -(a/2)) (hl : b ≤ y-1) :
    (a/2)*b ≤ z*(1-y) := by
  have h : (a/2)*b ≤ (-z)*(y-1) :=
    mul_le_mul (by linarith) hl hb.le (by linarith)
  linarith

theorem lost_mass (x y a e : ℝ) (h : 1 ≤ x+y) (ha : 0 < a)
    (hy : a*y ≤ e) : a-e ≤ a*x := by
  linarith [mul_le_mul_of_nonneg_left h ha.le]

theorem slope_error (m n p d : ℝ) (hm : m-p ≤ d) (hn : p-n ≤ d) :
    m-n ≤ 2*d := by linarith

theorem microscopic_factor (m n h e : ℝ) (he : 0 ≤ e) (hn : n-m ≤ e)
    (hp : 0 ≤ h) (hh : h ≤ 1) : h*n-h*m ≤ e := by
  linarith [mul_le_mul_of_nonneg_left hn hp, mul_le_mul_of_nonneg_right hh he]

theorem weighted_sample (p q u v c : ℝ) :
    p^2*u+q^2*v+2*p*q*c=(p+q)*(p*u+q*v)-p*q*(u+v-2*c) := by ring

theorem covariance_near (a b c p : ℝ) (hp : 0 ≤ p) (ha : a ≤ b)
    (hc : 0 ≤ c) : p*a+(1-p)*c ≤ p*b+c := by
  linarith [mul_le_mul_of_nonneg_left ha hp, mul_nonneg hp hc]

theorem variance_floor (p q a : ℝ) (hp : 0 ≤ p) (hq : p ≤ q)
    (ha : 0 ≤ a) : a*p^2 ≤ a*q^2 := by
  apply mul_le_mul_of_nonneg_left _ ha
  rw [sq, sq]
  exact mul_le_mul hq hq hp (le_trans hp hq)

theorem gaussian_probe (c v a : ℝ) :
    (-(2*v-2*c)/2+a)-(-v+c)=a := by ring

theorem physical_dimension (x k : ℝ) (h : k=2*x) :
    4-k=4-2*x := by linarith

#print axioms charge_difference
#print axioms newton_bound
#print axioms scaled_mass
#print axioms positive_flux
#print axioms survival_log
#print axioms survival_translation
#print axioms survival_error
#print axioms survival_upper
#print axioms survival_lower
#print axioms gaussian_ratio
#print axioms gaussian_condition
#print axioms association
#print axioms decreasing_test
#print axioms tilt_split
#print axioms cross_variance
#print axioms heat_interpolation
#print axioms integrability
#print axioms truncation_mass
#print axioms deterministic_factor
#print axioms centered_charge
#print axioms centered_heat
#print axioms energy_decreases
#print axioms energy_split
#print axioms centered_error
#print axioms far_dissipation
#print axioms far_dissipation_negative
#print axioms lost_mass
#print axioms slope_error
#print axioms microscopic_factor
#print axioms weighted_sample
#print axioms covariance_near
#print axioms variance_floor
#print axioms gaussian_probe
#print axioms physical_dimension

end DeterministicEntrance

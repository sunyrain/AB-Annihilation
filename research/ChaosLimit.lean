import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebra and scalar estimates supporting Chaos-Limit.tex.
   These statements isolate parts of the argument for independent checking. -/
namespace ChaosLimit

-- Equations (8) and (9).

theorem fast_heat (a b β w : ℝ) :
    a-β*b-w-(a-b-w)=(1-β)*b := by ring

theorem slow_heat (a b β w : ℝ) :
    a-β*b-w-β*(a-b-w)=(1-β)*(a-w) := by ring

theorem charge_recovery (u d a b β m w : ℝ)
    (hf : u-d=b-m) (hs : u-β*d=a-m-w) :
    a-b=(1-β)*d+w := by linarith

theorem time_interpolation :
    (2:ℝ)/3*(1/2)+(1-2/3)*(1/8)=3/8 := by norm_num

theorem approximation_gain (η : ℝ) (hη : η ≤ 1/24) :
    1/4 ≤ (2/3)*(1/2-η)-(1/3)*η-η := by linarith

-- Covariances, smoothing and spatial increment estimates.

theorem covariance_lag (x y a b : ℝ) :
    (b+x)*(a+y)-(a+x)*(b+y)=(b-a)*(y-x) := by ring

theorem heat_partition (h l : ℝ) :
    (h+l)^2-4*h*l=(h-l)^2 := by ring

theorem heat_variance_ratio (t s : ℝ) :
    4*t*s ≤ (s+t)^2 := by linarith [sq_nonneg (s-t)]

theorem kernel_weight (z y : ℝ)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hu : y ≤ 1) :
    z*(1-y)^2 ≤ (1+z)*(1-y) := by
  have h : 0 ≤ 1-y := sub_nonneg.mpr hu
  linarith [mul_nonneg (mul_nonneg hz hy) h]

theorem resolvent_exponent (ρ : ℝ) (hr : ρ ≤ 1/100000) :
    ρ+3/4 < 1 ∧ 3/4 ≤ 1-ρ := by constructor <;> linarith

theorem product_integrability (ρ : ℝ) (hr : ρ ≤ 1/100000) :
    ρ*128*(128-1)<4 ∧ ρ*(128-1)/2<1/16 := by constructor <;> linarith

theorem heat_gradient_exponent : (1:ℝ)/2+1/16<1 := by norm_num

theorem grid_exponent :
    (5:ℝ)/32-1/2+1/4<0 := by norm_num

-- Energy and the constant part of the field.

theorem reaction_split (x y a b r t : ℝ) :
    x*a+r-(y*b+t) = (x-y)*a+y*(a-b)+(r-t) := by ring

theorem monotone_source (x y u v M : ℝ)
    (h : (x-y)*(u-v) ≤ 0) (hM : 0 ≤ M) :
    (x-y)*((u-v)*M) ≤ 0 := by
  rw [← mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg h hM

theorem energy_absorption (G M X Y ε : ℝ)
    (h : G=M+X+Y) (hm : M ≤ 0)
    (hx : X ≤ ε) (hy : Y ≤ ε) : G ≤ 2*ε := by linarith

theorem smoothing_balance :
    (1:ℝ)/8-1/12/2=1/12 := by norm_num

theorem tilted_means (x y M N h : ℝ) :
    x*M-h*y*N=M*(x-h*y)+h*(M-N)*y := by ring

theorem mean_normalization (a b h ε : ℝ)
    (hb : 1 ≤ b) (hu : a-h*b ≤ ε) (hl : -ε ≤ a-h*b)
    (hs : -ε ≤ a-b) (ht : a-b ≤ ε) :
    -2*ε ≤ 1-h ∧ 1-h ≤ 2*ε := by
  by_cases hp : h ≤ 1
  · have hm : 0 ≤ (1-h)*(b-1) :=
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb)
    constructor <;> linarith
  · have hm : 0 ≤ (h-1)*(b-1) :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge hp)) (sub_nonneg.mpr hb)
    constructor <;> linarith

theorem difference_laplacian (a b d f A B D F w : ℝ)
    (h : a-b=(1-f)*d+w) (k : A-B=(1-F)*D+w) :
    a-A=b-B+(d-D)-f*d+F*D := by linarith

theorem recover_power :
    (2:ℝ)*(1/24)=1/12 ∧ (1:ℝ)/12 ≤ 1/8 := by norm_num

theorem scalar_uniqueness (E R : ℝ)
    (h : E=R) (he : 0 ≤ E) (hr : R ≤ 0) : E=0 ∧ R=0 := by
  constructor <;> linarith

theorem pointwise_strict (x y u v : ℝ)
    (h : (x-y)*(u-v)=0)
    (hm : x < y → v < u) (hn : y < x → u < v) : x=y := by
  rcases mul_eq_zero.mp h with hh | hh
  · linarith
  · rcases lt_trichotomy x y with hl | he | hg
    · linarith [hm hl]
    · exact he
    · linarith [hn hg]

-- Mean cancellation, probability tilting and the local dimension.

theorem survival_factor (k m t s x y f a : ℝ) (hm : m=1+k/2)
    (h : y-x=a-m*(t-s)-f) :
    (1+k/2)*(s-t)+x-y-f = -a := by rw [hm] at h; linarith

theorem field_trace (d h m t g : ℝ)
    (h₁ : d=h-m-t) : d+g=h+g-m-t := by linarith

theorem scaled_mass (k r w x : ℝ) :
    (4+k)*r-x = 4*r+(k*r+w/2)+(-x-w/2) := by ring

theorem tilted_dimension (k l e d x y : ℝ)
    (h : x= -2*k*l+d) (he : -e ≤ d) (hf : d ≤ e)
    (hy : -e ≤ y) (hz : y ≤ e) :
    -(4-k)*l-2*e ≤ -(4+k)*l-x+y ∧
    -(4+k)*l-x+y ≤ -(4-k)*l+2*e := by
  constructor <;> linarith

theorem dimension_exception (J d : ℝ)
    (hj : 0 ≤ J) (h : 1 ≤ d*J) : J ≤ d*J^2 := by
  linarith [mul_le_mul_of_nonneg_left h hj]

theorem nonzero_dimension_gap (k p q : ℝ)
    (hk : 0 < k) (hp : 0 < p) (hq : p < q) :
    4-q^2*k < 4-p^2*k := by
  have hs : 0 < q+p := by linarith
  linarith [mul_pos (mul_pos (sub_pos.mpr hq) hs) hk]


-- Renormalized powers and the two-center computation.

theorem normalization_split (X D H v w c : ℝ) :
    -(X+D+H)-(v+2*c+w)/2 = -X-v/2+(-c-D-H-w/2) := by ring

theorem normalization_power (X v p L k : ℝ) :
    p*(-X-v/2)-k*p*(p-1)*L/2 =
    (-p*X-p^2*v/2)+p*(p-1)*(v-k*L)/2 := by ring

theorem normalization_error (k h L s c : ℝ) :
    h*(L+s-c)-k*L = -k*c+(h-k)*(L-c)+h*s := by ring

theorem scale_variance (k v d : ℝ)
    (h : d=v+v-2*k) :
    k-v= -d/2 := by linarith

theorem tilt_shift (p c d f v : ℝ)
    (h : d=2*v-2*c) :
    p*(c-v+f)=p*(f-d/2) := by
  rw [h]
  ring

theorem mean_one_exponent (c d v : ℝ) :
    -c+(d-v/2)+(v/2+c-d)=0 := by ring

theorem product_tilt (x y v c p : ℝ) :
    (-p*x-p^2*v/2)+(-p*y-p^2*v/2)=
      -p*(x+y)-p^2*(2*v+2*c)/2+p^2*c := by ring

theorem two_center_cancellation (a b c j : ℝ) (h : c=j^2)
    (hx : a=j) (hy : b=j) : c-a*j-b*j+j^2=0 := by
  rw [h, hx, hy]
  ring

theorem two_center_error (a b c j r : ℝ)
    (h : -r ≤ c-j^2) (k : c-j^2 ≤ r)
    (hx : -r ≤ (a-j)*j) (hx' : (a-j)*j ≤ r)
    (hy : -r ≤ (b-j)*j) (hy' : (b-j)*j ≤ r) :
    -3*r ≤ c-a*j-b*j+j^2 ∧ c-a*j-b*j+j^2 ≤ 3*r := by
  constructor <;> linarith

theorem positive_power_error (p k : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hk : k ≤ 1/4) :
    0 < p/4-k*p*(1-p)/2 := by
  have h := mul_le_mul_of_nonneg_right hk
    (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))
  linarith [sq_nonneg p]

theorem mean_dimension (k m : ℝ)
    (h : m=1+k/2) :
    4-(4-k)=2*(m-1) := by linarith

end ChaosLimit

#print axioms ChaosLimit.fast_heat
#print axioms ChaosLimit.slow_heat
#print axioms ChaosLimit.charge_recovery
#print axioms ChaosLimit.time_interpolation
#print axioms ChaosLimit.approximation_gain
#print axioms ChaosLimit.covariance_lag
#print axioms ChaosLimit.heat_partition
#print axioms ChaosLimit.heat_variance_ratio
#print axioms ChaosLimit.kernel_weight
#print axioms ChaosLimit.resolvent_exponent
#print axioms ChaosLimit.product_integrability
#print axioms ChaosLimit.heat_gradient_exponent
#print axioms ChaosLimit.grid_exponent
#print axioms ChaosLimit.reaction_split
#print axioms ChaosLimit.monotone_source
#print axioms ChaosLimit.energy_absorption
#print axioms ChaosLimit.smoothing_balance
#print axioms ChaosLimit.tilted_means
#print axioms ChaosLimit.mean_normalization
#print axioms ChaosLimit.difference_laplacian
#print axioms ChaosLimit.recover_power
#print axioms ChaosLimit.scalar_uniqueness
#print axioms ChaosLimit.pointwise_strict
#print axioms ChaosLimit.survival_factor
#print axioms ChaosLimit.field_trace
#print axioms ChaosLimit.scaled_mass
#print axioms ChaosLimit.tilted_dimension
#print axioms ChaosLimit.dimension_exception
#print axioms ChaosLimit.nonzero_dimension_gap
#print axioms ChaosLimit.normalization_split
#print axioms ChaosLimit.normalization_power
#print axioms ChaosLimit.normalization_error
#print axioms ChaosLimit.scale_variance
#print axioms ChaosLimit.tilt_shift
#print axioms ChaosLimit.mean_one_exponent
#print axioms ChaosLimit.product_tilt
#print axioms ChaosLimit.two_center_cancellation
#print axioms ChaosLimit.two_center_error
#print axioms ChaosLimit.positive_power_error
#print axioms ChaosLimit.mean_dimension

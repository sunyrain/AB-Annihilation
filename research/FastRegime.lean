import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar identities and implications supporting Fast-Regime.tex.
   The stochastic estimates and particle-limit statements require review. -/
namespace FastRegime

theorem riccati_identity (t a b C : ℝ) :
    2*t*a-1+t^2*(-a*b-C) =
       -(t*a-1)^2+t^2*a*(a-b)-t^2*C := by ring

theorem mean_variance (a b A B C : ℝ)
    (h : 0 ≤ A+B+2*C) :
    a*b-(A+B)/2 ≤ a*b+C := by linarith

theorem preliminary_mean (M s : ℝ)
    (h : (M-1)^2 ≤ 4*M+s^2) (hs : 0 ≤ s)
    : M ≤ 7+s := by
    by_contra hh
    have hp : 7+s < M := lt_of_not_ge hh
    linarith [sq_nonneg (M-7-s), mul_nonneg hs (sub_nonneg.mpr hp.le)]

theorem heat_test (K d z : ℝ) (hd : 0 ≤ d) (hz : 0 ≤ z) (hk : d ≤ K) :
    (d-K)*z-2*d ≤ 0 := by
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) hz]

theorem heat_lag (s t h d : ℝ) (ht : s ≤ t)
    (hd : 1 ≤ d) :
    h ≤ h+d*(t-s) := by
  linarith [mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ht)]

theorem slow_balance (M S s h : ℝ)
    (hopt : s^2*S = M*h^2) :
    (M*h^2+S*s^2)^2 = 4*M*h^2*S*s^2 := by
  have hq : S*s^2 = M*h^2 := by linarith
  calc
    _ = 4*(M*h^2)*(S*s^2) := by rw [hq]; ring
    _ = _ := by ring

theorem delay_bound (δ a b : ℝ)
    (ha : a^3 = b) (hd : 0 ≤ a) (h : a ≤ δ) :
    b ≤ δ^3 := by
  have hδ : 0 ≤ δ := hd.trans h
  linarith [mul_nonneg (sub_nonneg.mpr h)
           (add_nonneg (add_nonneg (sq_nonneg δ) (mul_nonneg hd hδ)) (sq_nonneg a))]

theorem path_rate (e d : ℝ) (he : 0 < e) (hd : d ≤ 1/3) (hu : d ≤ e/2) :
    1+(1+(-5-e))/3 ≤ -d ∧ 1+3/2+(-5-e)/2 ≤ -d := by
  constructor <;> linarith

theorem exit_optimization (c n l u : ℝ)
    (h : u=c*n*l) :
    u^2/2-c*n*u*l = -(c*n*l)^2/2 := by rw [h]; ring

theorem exit_tail (n l c a : ℝ) (h : n*a ≤ c^2*n^2*l/4) :
    n*a-c^2*n^2*l/2 ≤ -(c^2*n^2*l/4) := by linarith

theorem translated_gaussian (x y : ℝ) :
    x^2/2-y^2 ≤ (x-y)^2 := by linarith [sq_nonneg (x-2*y)]

theorem heat_window (d t h l : ℝ)
    (hl : h ≤ l) (h1 : d ≤ t) (h2 : t ≤ d+h) :
    2*l ≤ 2*l+d+h-t ∧ 2*l+d+h-t ≤ 3*l := by
  constructor <;> linarith

theorem loss_comparison (l R Q c : ℝ)
    (hr : 0 ≤ R) (hc : Q ≤ l*R) (h : l ≤ c) :
    Q ≤ c*R := hc.trans (mul_le_mul_of_nonneg_right h hr)

theorem path_relative (M L x y : ℝ) (hm : 1 ≤ M)
    (hl : 0 ≤ L) (hy : 0 ≤ y) (hs : x^2=M*y^2) :
    L*x ≤ L*M*y := by
  have h1 : 0 ≤ M := by linarith
  have h2 : M*y^2 ≤ M^2*y^2 := by
    linarith [mul_nonneg (mul_nonneg h1 (sub_nonneg.mpr hm)) (sq_nonneg y)]
  have h3 : x ≤ M*y := by
    by_contra hc
    have h4 : M*y < x := lt_of_not_ge hc
    have h5 : 0 < x := lt_of_le_of_lt (mul_nonneg h1 hy) h4
    linarith [mul_pos (sub_pos.mpr h4) (add_pos_of_pos_of_nonneg h5 (mul_nonneg h1 hy))]
  linarith [mul_le_mul_of_nonneg_left h3 hl]

theorem mean_exclusion (M z e : ℝ)
    (hm : 1 ≤ M) (he : e ≤ 1/10) (hz : z ≤ 1/4)
    (h : M-e ≤ 2*M*z+e) : False := by
  linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ M by linarith)]

theorem path_exception (L H p D : ℝ) (hL : 0 ≤ L)
    (hp : p ≤ H*L) (hD : D=100*(H+1)) :
    50*p*L ≤ D*L^2/2 := by
  rw [hD]
  linarith [mul_le_mul_of_nonneg_right hp hL, sq_nonneg L]

theorem centered_product (a b c e r m : ℝ) :
    (r*b-1)*a-((r*e-1)*c+r*m) =
       r*c*(b-e)+(r*e-1)*(a-c)+r*((a-c)*(b-e)-m) := by ring

theorem refined_fast_exponent (e : ℝ) (he : 0 ≤ e) :
    (-5-e)/2+1/4 ≤ -9/4 := by linarith

theorem refined_slow_exponent : (1:ℝ)-9/4 = -5/4 := by norm_num

theorem paired_product (a A b B : ℝ) :
    a*b-A*B = (b+B)/2*(a-A)+(a+A)/2*(b-B) := by ring

theorem young_gain :
    (3:ℝ)/4*(8/7)<1 ∧ (1:ℝ)/2+4*(7/8-1)=0 := by norm_num

theorem cutoff_equation (u t l f h v q w d : ℝ) (hs : t-d*l=f) :
    h*t+v*u-d*(h*l+2*w+u*q) =
       h*f+(v+d*q)*u-2*d*(w+u*q) := by
  rw [← hs]
  ring

theorem tilt_energy (a b w g : ℝ) (ha : 0 ≤ a) :
    -2*a*w^2+2*a*w*b+2*w*g ≤ -a*w^2+a*b^2+2*w*g := by
  linarith [mul_nonneg ha (sq_nonneg (w-b))]

theorem multiplier (h z t : ℝ) (hh : 0 ≤ h) (hz : 0 ≤ z) (ht : z ≤ h) :
    (h+z)^2+4*z*t^2 ≤ 4*h*(h+t^2) := by
  linarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 3*h+z by linarith),
            mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]

theorem source_cost (X Y K : ℝ) (hk : 0 ≤ K) :
    2*K*X*Y ≤ K*X^2+K*Y^2 := by linarith [mul_nonneg hk (sq_nonneg (X-Y))]

theorem moment_homogeneity (p k : ℝ) :
    2*(p-k)+p*(k-2) = k*(p-2) := by ring

theorem moment_endpoints (p n : ℝ) :
    2*(p*n-p)*p/2+p*(p-2*n) = n*p*(p-2) := by ring

theorem moment_factor (p q : ℝ) (h : 4 ≤ p) (hq : p*q=4) :
    q-2 ≤ -1 := by
  by_contra hc
  have ht : 1 < q := by linarith
  linarith [mul_pos (show 0 < p by linarith) (sub_pos.mpr ht)]

theorem projection_interpolation (a : ℝ) :
    (1-4*a)/2+4*a/4 = 1/2-a := by ring

theorem pair_source (e c t A B : ℝ) :
    t*(e*A+c*B)=A+B+(t*e-1)*A+(t*c-1)*B := by ring

theorem homogeneous_source (a b t : ℝ) :
    (t*a-1)+(t*b-1)+(t*a-1)*(t*b-1) = t^2*a*b-1 := by ring

theorem weighted_moment_cost (z h b : ℝ)
    (hz : 0 ≤ z) (hh : h ≤ b) : z*h ≤ z*b := by
  exact mul_le_mul_of_nonneg_left hh hz

theorem charge_first (k w u v t : ℝ) :
    (-k*w*u-v*t)-(-w*v-u*t) = -k*w*u+w*v+(u-v)*t := by ring

theorem charge_second (k w u v t : ℝ) :
    -k*w*(-k*w*u-v*t)+w*(-w*v-u*t)+(-k*w*u+w*v+(u-v)*t)*t
       -(u-v)*t^2+(k+1)*w*(-k*w*u+w*v+(u-v)*t)+k*w^2*(u-v) = 0 := by ring

theorem neutral_charge (X Y I v : ℝ) :
    v*(X-I)-v*(Y-I)=v*(X-Y) := by ring

theorem neutral_zero_mode (v : ℝ) : v*(1-(1-v)) = v^2 := by ring

theorem neutral_fast_equation (v K w I X Y : ℝ)
    (h : (K-1)*w*I = v*(Y-X)) :
    -v*(X-I)-K*w*X+(v+w)*I-v*X+K*w*(X-I)+v*(X+Y-2*I) = 0 := by
  linarith

theorem neutral_slow_equation (v w I X Y : ℝ) :
    -v*(Y-I)-w*Y+(v+w)*I-v*X+w*(Y-I)+v*(X+Y-2*I)=0 := by ring

theorem incoming_product (z : ℝ) : z+(-1)*(1-z) = -(1-2*z) := by ring

theorem heat_measure_mass (v : ℝ) (hv : 0 ≤ v) :
    1+(1-v) ≤ 2 := by linarith

theorem entrance_neutral (s t m : ℝ) (h : s*m=1) :
    s^2*t^2*m = s*t^2 := by
  calc
    _ = s*t^2*(s*m) := by ring
    _ = _ := by rw [h]; ring

theorem uniqueness (a b : ℝ) (ha : 0 ≤ a) (hb : b < 1) (h : a ≤ b*a) :
    a=0 := by
  by_contra hc
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hc)
  linarith [mul_pos hp (sub_pos.mpr hb)]

theorem paired_moment_bootstrap (r R y Y w : ℝ)
    (h : y ≤ r+Y^2/2) (hu : 0 ≤ Y) (hv : Y ≤ 2*R+w)
    (hr : 4*R^2 ≤ r) : y ≤ 2*r+w^2 := by
  have hp : 0 ≤ 2*R+w := hu.trans hv
  linarith [sq_nonneg (2*R-w),
            mul_nonneg (sub_nonneg.mpr hv) (add_nonneg hp hu)]

theorem terminal_error (a b : ℝ) : 2*a^2+2*b^2-(a+b)^2=(a-b)^2 := by ring

theorem coefficient_power (n m : ℝ) :
    (3*n-2)/2+(3*m-2)/2+1 = (3*(n+m)-2)/2 := by ring

theorem remainder_power (m : ℝ) :
    (3*(2*m+1)-2)/2+1/2=3*m+1 := by ring

theorem difference_bilinear (x y s t : ℝ) :
    x*y-s*t = (x-s)*y+s*(y-t) := by ring

theorem excess_identity (a b c : ℝ) (ha : a=c) (hb : b=c) :
    -(c-a-b+1) = c-1 := by linarith

theorem covariance_error (x X y Y : ℝ) :
    x*y-X*Y=(x-X)*y+X*(y-Y) := by ring

theorem square_integral (a l m n : ℝ) :
    (a*l-(1+2*a)*m+(1+a)*n) -
    (-a^2*l/2+(a^2-1)*m+(1-a^2/2)*n-1/2)
      = 1/2 - a*(1+a/2)*(2*m-l-n) := by ring

theorem triangular_second_moment (r : ℝ) :
   (2-r)-(2-r)^2+(2-r)^3/6 = -2/3+r-r^3/6 := by ring

theorem limit_constant (l : ℝ) : l-(l-1/2)=1/2 := by ring

theorem coefficient_monotone (A B r : ℝ) (h : A ≤ B) (hr : r ≤ 2) :
    A*(2+(B-1)*r) ≤ B*(2+(A-1)*r) := by
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]

theorem units_relation (k : ℝ) :
    (k+1)^2-(k-1)^2=4*k := by ring

theorem radial_weight (s d k h : ℝ) (hh : h=d+(k-1)*s) :
    k^2*s*(k-1)=k^2*(h-d) := by rw [hh]; ring

theorem integrable_difference (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1-(1-x)*(1-y) ≤ x+y := by linarith [mul_nonneg hx hy]

theorem heat_ratio_error (r k : ℝ) (hr : 0 ≤ r) (hu : r ≤ 2)
    (hk : 1 ≤ k) :
    0 ≤ (2+(k-1)*r)^2-(k*r)^2 := by
  linarith [sq_nonneg (2-r),
            mul_nonneg (mul_nonneg (show 0 ≤ k by linarith) hr) (sub_nonneg.mpr hu)]

theorem interaction_size (x y : ℝ) :
    4*x*y ≤ (x+y)^2 := by linarith [sq_nonneg (x-y)]

end FastRegime

#print axioms FastRegime.riccati_identity
#print axioms FastRegime.mean_variance
#print axioms FastRegime.preliminary_mean
#print axioms FastRegime.heat_test
#print axioms FastRegime.heat_lag
#print axioms FastRegime.slow_balance
#print axioms FastRegime.delay_bound
#print axioms FastRegime.path_rate
#print axioms FastRegime.exit_optimization
#print axioms FastRegime.exit_tail
#print axioms FastRegime.translated_gaussian
#print axioms FastRegime.heat_window
#print axioms FastRegime.loss_comparison
#print axioms FastRegime.path_relative
#print axioms FastRegime.mean_exclusion
#print axioms FastRegime.path_exception
#print axioms FastRegime.centered_product
#print axioms FastRegime.refined_fast_exponent
#print axioms FastRegime.refined_slow_exponent
#print axioms FastRegime.paired_product
#print axioms FastRegime.young_gain
#print axioms FastRegime.cutoff_equation
#print axioms FastRegime.tilt_energy
#print axioms FastRegime.multiplier
#print axioms FastRegime.source_cost
#print axioms FastRegime.moment_homogeneity
#print axioms FastRegime.moment_endpoints
#print axioms FastRegime.moment_factor
#print axioms FastRegime.projection_interpolation
#print axioms FastRegime.pair_source
#print axioms FastRegime.homogeneous_source
#print axioms FastRegime.weighted_moment_cost
#print axioms FastRegime.charge_first
#print axioms FastRegime.charge_second
#print axioms FastRegime.neutral_charge
#print axioms FastRegime.neutral_zero_mode
#print axioms FastRegime.neutral_fast_equation
#print axioms FastRegime.neutral_slow_equation
#print axioms FastRegime.incoming_product
#print axioms FastRegime.heat_measure_mass
#print axioms FastRegime.entrance_neutral
#print axioms FastRegime.uniqueness
#print axioms FastRegime.paired_moment_bootstrap
#print axioms FastRegime.terminal_error
#print axioms FastRegime.coefficient_power
#print axioms FastRegime.remainder_power
#print axioms FastRegime.difference_bilinear
#print axioms FastRegime.excess_identity
#print axioms FastRegime.covariance_error
#print axioms FastRegime.square_integral
#print axioms FastRegime.triangular_second_moment
#print axioms FastRegime.limit_constant
#print axioms FastRegime.coefficient_monotone
#print axioms FastRegime.units_relation
#print axioms FastRegime.radial_weight
#print axioms FastRegime.integrable_difference
#print axioms FastRegime.heat_ratio_error
#print axioms FastRegime.interaction_size

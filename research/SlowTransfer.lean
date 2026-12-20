import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebra underlying Slow-Transfer.tex. The analytic, stochastic and
   particle-limit arguments in that note require separate review. -/
namespace SlowTransfer

-- Flux and integrated kernels, Sections 2 to 4.

theorem mean_identity (a b m t : ℝ) (ha : m = a-b) :
    a*t-b*t = m*t := by rw [ha]; ring

theorem signed_flux (a b u v β : ℝ) :
    (a+u)-β*(b-v)-(a-β*b) = u+β*v := by ring

theorem occupation (a b β l : ℝ) :
    -(a+β*b)-l*(a+b) = -((1+l)*a+(β+l)*b) := by ring

theorem occupation_gain (a b β l : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    a+β*b ≤ (1+l)*a+(β+l)*b := by
  linarith [mul_nonneg hl (add_nonneg ha hb)]

theorem schur_inner (u v m X y : ℝ)
    (hu : 0 ≤ u) (hm : 0 ≤ m) (hy : u*y ≤ v) (h : X ≤ m*y) :
    u*X ≤ m*v := by
  linarith [mul_le_mul_of_nonneg_left h hu, mul_le_mul_of_nonneg_left hy hm]

theorem schur_split (m x u : ℝ)
    (hu : 0 ≤ u) (h : m*x ≤ 1+u) :
    m*x ≤ (1+u)^2 := by
  linarith [sq_nonneg u]

theorem translated_kernel_square (x y d D : ℝ) :
    D*(D-d)*x^2+d*D*y^2-d*(D-d)*(x-y)^2 =
      ((D-d)*x+d*y)^2 := by ring

theorem translated_kernel (x y d D : ℝ) :
    d*(D-d)*(x-y)^2 ≤ D*(D-d)*x^2 + d*D*y^2 := by
  linarith [translated_kernel_square x y d D, sq_nonneg ((D-d)*x+d*y)]

theorem retained_lag (ζ β u m h l : ℝ)
    (h1 : h*m = ζ^2*β*u) (h2 : l*m = ζ*β*u) (hm : 0 < m) :
    h = ζ*l := by
  apply mul_right_cancel₀ hm.ne'
  rw [h1, mul_assoc ζ l m, h2]
  ring

theorem common_center_power :
    (1:ℝ)/16-1+2*(2/16+1/16) = -(9/16) := by norm_num

theorem dyadic_deletion_power :
    (1:ℝ)/16*(1+1/16)-1/16 = 1/256 := by norm_num

theorem earlier_window (c m β u : ℝ)
    (hu : 0 ≤ u) (h : c*m*β ≤ 1/4) :
    c*m*β*u ≤ u/4 := by linarith [mul_le_mul_of_nonneg_right h hu]

theorem heat_product_ratio (d D b : ℝ)
    (h : 5*b ≤ D) (hd : d ≤ b) :
    4*b ≤ D-d := by linarith

theorem heat_product_cost (b d D : ℝ)
    (hd : d ≤ b) (h : 5*b ≤ D) (x : ℝ) (hx : 0 ≤ x) :
    4*b*x ≤ (D-d)*x := by
  exact mul_le_mul_of_nonneg_right (heat_product_ratio d D b h hd) hx

theorem lower_transfer (a b h d c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : h-a ≤ d) :
    h-c*b-d ≤ a := by linarith [mul_nonneg hc hb]

theorem loss_expansion (m n b x y : ℝ) :
    (b*m+x)*(1+n*(b+y)) = b*m+n*b^2*m+n*b*m*y+x+n*b*x+n*x*y := by ring

theorem weighted_linear (z m : ℝ) :
    2*m*z ≤ m^2+z^2 := by linarith [sq_nonneg (m-z)]

theorem weighted_mixed (x y r : ℝ) (hr : r^2 ≤ r) :
    2*x*r*y ≤ x^2+r*y^2 := by
  linarith [sq_nonneg (x-r*y), mul_le_mul_of_nonneg_right hr (sq_nonneg y)]

theorem window_budget (a e n r b : ℝ)
    (h₁ : r ≤ e*n/4) (h₂ : b ≤ e*n/4)
    (h₃ : a ≥ n-r-b-e*n/2) :
    a ≥ n-e*n := by linarith

theorem mean_bound (L C N ε : ℝ)
    (h : (1-ε)*N ≤ 2*L+C) (hε : ε ≤ 1/6)
    (hc : C ≤ L/2) (hn : 0 ≤ N) :
    N ≤ 3*L := by linarith [mul_le_mul_of_nonneg_right hε hn]

theorem survival_budget (n L N ε : ℝ)
    (hn : L ≤ n) (h : N ≤ 3*L) (he : 0 ≤ ε) :
    L-n+ε*N ≤ 3*ε*L := by linarith [mul_le_mul_of_nonneg_left h he]

-- Local reference, path errors and relative normalization.

theorem local_laplacian (q w Tq : ℝ) :
    Tq - w - (Tq-q) = q-w := by ring

theorem local_derivative (F w TF Tq : ℝ) :
    TF + (Tq-w) - Tq - (TF-F) = F-w := by ring

theorem slow_ito (a b β w : ℝ) :
    a-β*b-β*((a-b)-w) = (1-β)*a+β*w := by ring

theorem fast_ito (a b β w : ℝ) :
    a-β*b-((a-b)-w) = (1-β)*b+w := by ring

theorem path_noise (m r u y z : ℝ)
    (h : z=r-m-u+y) :
    m=r-z-u+y := by linarith

theorem path_normalization (a ws wr f g x u : ℝ)
    (ha : a=f+wr-ws-x) (hg : g=f-u) :
    u+wr+g-a=ws+x := by linarith

theorem common_bias (a b A B β : ℝ) (h : a-b=A-B) :
    a-β*b-(A-β*B) = (1-β)*(a-A) := by
  linarith [congrArg (fun z : ℝ => β*z) h]

theorem paired_laplacian (d a b β w : ℝ)
    (ha : w-β*d=a) (hb : w-d=b) : (1-β)*d=a-b := by linarith

theorem paired_flux (d a b β w : ℝ)
    (ha : w-β*d=a) (hb : w-d=b) : (1-β)*w=a-β*b := by
  rw [← ha, ← hb]
  ring

theorem shared_gradient (L₁ L₂ V₁ V₂ H g : ℝ)
    (h₁ : V₁=L₁-H+g) (h₂ : V₂=L₂-H+g) :
    V₁-V₂=L₁-L₂ := by linarith

theorem heat_interpolation (p : ℝ) (hp : 2 ≤ p) :
    0 < 2*p-1 ∧ 2*p-1 ≤ 2*p := by constructor <;> linarith

theorem correlation_gain (x y a b h : ℝ)

    (hx : x^2 ≤ h*a) (hy : y^2 ≤ h*b) :
    2*x*y ≤ h*(a+b) := by linarith [sq_nonneg (x-y)]

theorem double_resampling (x X y Y : ℝ) :
    x*y-X*Y = (x-X)*y+X*(y-Y) := by ring

theorem shifted_difference (x y c d : ℝ) :
    c*x-d*y = c*(x-y)+(c-d)*y := by ring

theorem transferred_error (x y X Y : ℝ) :
    x*(X-1)-y*(Y-1) = (x-y)*(X-1)+y*(X-Y) := by ring

theorem gaussian_pairing (u v c x y : ℝ) :
    (-x-u/2)+(-y-v/2) = -(x+y)-(u+2*c+v)/2+c := by ring

theorem restricted_pairing (x y X Y g h : ℝ) :
    (g*x+h*X)+(g*y+h*Y) = g*(x+y)+h*(X+Y) := by ring

theorem unit_moment (b c x y u : ℝ)
    (hb : b = c*x) (hc : c*y = u) :
    b*y = u*x := by rw [hb, ← hc]; ring

theorem remote_noise_power (P : ℝ) :
    2*P-2*(P+2) = -4 := by ring

theorem near_pair_volume (P A J : ℝ)
    (h : J=A+2*P+12) :
    2*P+4-J+(A+1) = -7 := by rw [h]; ring

theorem log_length_order (P : ℝ) :
    2*P-(2*P+12) = -12 := by ring

theorem small_mean_field (f c g : ℝ)
    (h : f=g*c) (hc : 0 < c) :
    f/c = g := by rw [h, mul_div_cancel_right₀ _ hc.ne']

-- Exact positive parts and the closing inequalities.

theorem positive_sink (a b X G : ℝ) :
    X*((a-b)-G)+b*(X-1) = (X*a-b)-X*G := by ring

theorem negative_sink (a b Y G : ℝ) :
    Y*(-(a-b)-G)+a*(Y-1) = (Y*b-a)-Y*G := by ring

theorem nonpositive_gradient (a b X G : ℝ)
    (hx : 0 ≤ X) (hg : 0 ≤ G) :
    X*((a-b)-G)+b*(X-1) ≤ X*a-b := by
  rw [positive_sink]
  linarith [mul_nonneg hx hg]

theorem recover_slow_component (b B E X : ℝ)
    (h : E=b*X-B) :
    b-B = E-b*(X-1) := by linarith

theorem test_second_moment (m x p h : ℝ)
    (hm : 1/2 ≤ m) (hx : m ≤ 1/4+x) (hp : x^2 ≤ p*h) :
    1/16 ≤ p*h := by
  linarith [mul_nonneg (show 0 ≤ x-1/4 by linarith)
      (show 0 ≤ x+1/4 by linarith)]

theorem test_count (N d z g : ℝ) (hn : 0 ≤ N)
    (hd : d ≤ N/4) (hz : z ≤ N/100)
    (hg : N ≤ g+d+16*z) :
    N/2 ≤ g := by linarith

theorem survival_test (u a k : ℝ)
    (h : 1/4 ≤ u*a) (hk : 0 ≤ k) : k ≤ 4*u*k*a := by
  linarith [mul_le_mul_of_nonneg_left h hk]

theorem survival_power (A c C : ℝ) (h : 4*(C+1) ≤ c*A) :
    C-c*A/4 ≤ -1 := by linarith

theorem square_identity (dt lap : ℝ) :
    (dt-lap)^2 = dt^2 + lap^2 - 2*dt*lap := by ring

theorem dissipative_estimate (E A B C : ℝ)
    (he : E=A+B+C) (h₁ : 0 ≤ A) (h₂ : 0 ≤ C) : B ≤ E := by linarith

theorem fast_product (a b A B : ℝ) :
    a*b-A*B=(a+A)/2*(b-B)+(b+B)/2*(a-A) := by ring

theorem close_difference (D ρ : ℝ)
    (h : D ≤ ρ*D) (hρ : ρ < 1) (hd : 0 ≤ D) : D = 0 := by
  by_contra hne
  have hp : 0 < D := lt_of_le_of_ne hd (Ne.symm hne)
  linarith [mul_pos (sub_pos.mpr hρ) hp]

-- Gaussian tilt, normalizing constants and growth exponents.

theorem variance_rectangle (a b c d : ℝ) :
    (b+c)*(a+d)-(a+c)*(b+d) = (b-a)*(d-c) := by ring

theorem covariance_partition (I J K A B C : ℝ)
    (h₁ : I=A+B-2*C)
    (h₂ : J=K-A) :
    I+J=K+B-2*C := by linarith

theorem variance_cross (x b : ℝ) :
    (x+b)^2 = x^2+2*x*b+b^2 := by ring

theorem variance_compose (a b c x y : ℝ) :
    -(x+y)-(a+2*c+b)/2 = (-x-a/2)+(-y-b/2)-c := by ring

theorem variance_scaling (D L m k u v w z : ℝ)
    (h1 : u+(m-1)*D*L=k/2*(D*L+v)+w)
    (h2 : u+(m-1)*2*D*L=k/2*(2*D*L+z)+w) :
    (m-1-k/2)*D*L=k/2*(z-v) := by linarith

theorem variance_scaling_errors (D L m k u v w z r t : ℝ)
    (h1 : u+(m-1)*D*L=k/2*(D*L+v)+w+r)
    (h2 : u+(m-1)*2*D*L=k/2*(2*D*L+z)+w+t) :
    (m-1-k/2)*D*L=k/2*(z-v)+t-r := by linarith

theorem tiny_strength_split (d x : ℝ)
    (h : -d/4 ≤ x) :
    -d-2*x ≤ -d/2 := by linarith

theorem terminal_moment_power (p : ℝ) (hp : 2 ≤ p) :
    0 < 4*p-2 ∧ 4*p-2 ≤ 4*p := by constructor <;> linarith

theorem lag_interpolation :
    (1:ℝ)/2 = (1-2/3)*1+(2/3)*(1/4) := by norm_num

theorem lag_integrable (p k : ℝ) (h : p^2*k ≤ 1/4) :
    2/3+p^2*k/2 ≤ 19/24 ∧ (19:ℝ)/24<1 := by
  constructor <;> linarith

theorem local_increment_variance (x y v : ℝ)
    (h : x^2 = v) (k : y^2 = v) :
    (x-y)^2 = 2*(v-x*y) := by linarith

theorem tilt_increment (d c v : ℝ)
    (h : d=2*v-2*c) :
    c-v= -d/2 := by linarith

theorem local_gaussian_moment (p v x : ℝ) :
    p*(-x-v/2) = (-p*x-p^2*v/2)+p*(p-1)*v/2 := by ring

theorem pair_count_exponent (n k : ℝ)
    (h : k*n*(n-1) ≤ 1) :
    2*k*(n*(n-1)/2)<4 := by linarith

theorem small_positive_moment (p k : ℝ)
    (hp : 0 < p) (hq : p < 1) (hk : k ≤ 1/8) :
    -p/8 < k*p*(p-1)/2 := by
  have h : k*(p*(1-p)) ≤ 1/8*(p*(1-p)) :=
    mul_le_mul_of_nonneg_right hk (mul_nonneg hp.le (sub_nonneg.mpr hq.le))
  linarith [sq_nonneg p]

theorem moment_coefficient (p k : ℝ) :
    (p^2-p)*(k/16)/2 = k*p*(p-1)/32 := by ring

end SlowTransfer

#print axioms SlowTransfer.mean_identity
#print axioms SlowTransfer.signed_flux
#print axioms SlowTransfer.occupation
#print axioms SlowTransfer.occupation_gain
#print axioms SlowTransfer.schur_inner
#print axioms SlowTransfer.schur_split
#print axioms SlowTransfer.translated_kernel_square
#print axioms SlowTransfer.translated_kernel
#print axioms SlowTransfer.retained_lag
#print axioms SlowTransfer.common_center_power
#print axioms SlowTransfer.dyadic_deletion_power
#print axioms SlowTransfer.earlier_window
#print axioms SlowTransfer.heat_product_ratio
#print axioms SlowTransfer.heat_product_cost
#print axioms SlowTransfer.lower_transfer
#print axioms SlowTransfer.loss_expansion
#print axioms SlowTransfer.weighted_linear
#print axioms SlowTransfer.weighted_mixed
#print axioms SlowTransfer.window_budget
#print axioms SlowTransfer.mean_bound
#print axioms SlowTransfer.survival_budget
#print axioms SlowTransfer.local_laplacian
#print axioms SlowTransfer.local_derivative
#print axioms SlowTransfer.slow_ito
#print axioms SlowTransfer.fast_ito
#print axioms SlowTransfer.path_noise
#print axioms SlowTransfer.path_normalization
#print axioms SlowTransfer.common_bias
#print axioms SlowTransfer.paired_laplacian
#print axioms SlowTransfer.paired_flux
#print axioms SlowTransfer.shared_gradient
#print axioms SlowTransfer.heat_interpolation
#print axioms SlowTransfer.correlation_gain
#print axioms SlowTransfer.double_resampling
#print axioms SlowTransfer.shifted_difference
#print axioms SlowTransfer.transferred_error
#print axioms SlowTransfer.gaussian_pairing
#print axioms SlowTransfer.restricted_pairing
#print axioms SlowTransfer.unit_moment
#print axioms SlowTransfer.remote_noise_power
#print axioms SlowTransfer.near_pair_volume
#print axioms SlowTransfer.log_length_order
#print axioms SlowTransfer.small_mean_field
#print axioms SlowTransfer.positive_sink
#print axioms SlowTransfer.negative_sink
#print axioms SlowTransfer.nonpositive_gradient
#print axioms SlowTransfer.recover_slow_component
#print axioms SlowTransfer.test_second_moment
#print axioms SlowTransfer.test_count
#print axioms SlowTransfer.survival_test
#print axioms SlowTransfer.survival_power
#print axioms SlowTransfer.square_identity
#print axioms SlowTransfer.dissipative_estimate
#print axioms SlowTransfer.fast_product
#print axioms SlowTransfer.close_difference
#print axioms SlowTransfer.variance_rectangle
#print axioms SlowTransfer.covariance_partition
#print axioms SlowTransfer.variance_cross
#print axioms SlowTransfer.variance_compose
#print axioms SlowTransfer.variance_scaling
#print axioms SlowTransfer.variance_scaling_errors
#print axioms SlowTransfer.tiny_strength_split
#print axioms SlowTransfer.terminal_moment_power
#print axioms SlowTransfer.lag_interpolation
#print axioms SlowTransfer.lag_integrable
#print axioms SlowTransfer.local_increment_variance
#print axioms SlowTransfer.tilt_increment
#print axioms SlowTransfer.local_gaussian_moment
#print axioms SlowTransfer.pair_count_exponent
#print axioms SlowTransfer.small_positive_moment
#print axioms SlowTransfer.moment_coefficient

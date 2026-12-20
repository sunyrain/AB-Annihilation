import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected exact algebra and scalar implications for Doubling-Contrast.tex.
   No PDE, stochastic limit or interval program is formalized here. -/
namespace DoublingContrast

theorem charge_derivative (K A B g : ℝ) :
    (K*A-g)-(B-g) = (A-B)+(K-1)*A := by ring

theorem gaussian_operator (d z η C X : ℝ) :
    d*(z*(46-X/4)+2*(-46+X/2))+η*z*(-46+X/2)+C*(46-X)
    = 46*(C-2*d+(d-η)*z)-X*(C-d+(d/2-η)*z/2) := by ring

theorem gaussian_tail (z : ℝ) (hz : 18 ≤ z) :
    4.05-2+(1-1.236)*z < 0 ∧
    4.05-1+(1/2-1.236)*z/2 < 4.05-2+(1-1.236)*z ∧
    4.05-4+(2-1.236)*z > 0 ∧ 4.05-2+(1-1.236)*z/2 < 0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem delay_decay (E y E' : ℝ)
    (he : 180 ≤ E) (hy : E^2 ≤ 180*y) (hd : E' ≤ -2*y+180) :
    E' ≤ -E^2/180 := by nlinarith [sq_nonneg (E-180)]

theorem delay_split : (2:ℝ)*(495+4)+9^2 < 1100 := by norm_num

theorem heat_completion (D X Y Z : ℝ) (hd : 0 ≤ D) :
    -2*D*(X-Y)^2-2*D*Z*(X-Y) ≤ -D*(X-Y)^2 + D*Z^2 := by
  linarith [mul_nonneg hd (sq_nonneg (X-Y+Z))]

theorem stopped_completion (r U V : ℝ) :
    (1-r^2)*((V-U)^2-r^2*U^2)+r^2*V^2 ≥ 0 := by
  linarith [sq_nonneg ((1-r^2)*U-V)]

theorem rate_pair (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    4*(a*b+c*d) ≤ (a+b+c+d)^2 := by
  linarith [sq_nonneg (a-b), sq_nonneg (c-d),
            mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd)]

theorem rate_square (u v : ℝ) :
    (u^2+v^2)/4 = (((u+v)/2)^2+((u-v)/2)^2)/2 := by ring

theorem reaction_change (u v U V A B C D h : ℝ) :
    (-v*A+u*B)-(-V*C+U*D) =
      -(v+V)/2*(A-C)+((u+U)/2+h)*(B-D)
      +(-(v-V)*(A+C)+(u-U)*(B+D))/2-h*(B-D) := by ring

theorem diffusion_remainder (K c e g X Y : ℝ) :
    (c+e)*g*(K*X-Y)-(K*c+e)*g*(X-Y) =
      (K-1)*g*(e*X+c*Y) := by ring

theorem first_square (R e F : ℝ) :
    R*e+R*(e-F)-R^2 = (e-F/2)^2-(R-e+F/2)^2 := by ring

theorem second_square (R c h F : ℝ) :
    -R*c+R*(c+h+F)-R^2 = (h+F)^2/4-(R-(h+F)/2)^2 := by ring

theorem rate_gap_low (x y t : ℝ) (hx : 0 ≤ x) (hu : x ≤ 0.854)
    (ht : 0 ≤ t) (hu' : t ≤ 1) (hy : y ≤ (1+t)/2) :
    0.13 ≤ 1+t-y-x^2/2-t^2/4 := by
  linarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 0.854+x by linarith),
            mul_nonneg ht (sub_nonneg.mpr hu')]

theorem rate_gap_high (x y t : ℝ) (hx : 0.854 ≤ x)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hy : y ≤ 4*x*(1-x)) :
    0.13 ≤ 1+t-y-x^2/2-t^2/4 := by
  linarith [sq_nonneg (x-0.854), mul_nonneg ht (sub_nonneg.mpr hu)]

theorem tilt_square (N v : ℝ) :
    4.48*N*v-142*v^2 ≤ 2.24^2*N^2/142 := by
  linarith [sq_nonneg (142*v-2.24*N)]

theorem tilt_coercivity :
    (0.071:ℝ) < 0.13-2.24^2/142-4.48/190 := by norm_num

theorem tilt_absorption (N a : ℝ) (ha : 0 ≤ a)
    (hn : 0.071*N^2 ≤ 2.45*N*a+a^2/4) :
    N ≤ 40*a := by
  by_contra h
  have hn' := lt_of_not_ge h
  have hp : 0 < N-40*a := sub_pos.mpr hn'
  linarith [mul_pos hp hp, mul_nonneg hp.le ha, sq_nonneg a]

theorem kernel_decay (R : ℝ) :
    -(R-1)^2/16 ≤ 1-R^2/18-R^2/512 := by
  linarith [sq_nonneg (23*R-288)]

theorem ball_tilt (R : ℝ) :
    R^2/40-2 ≤ (R-4)^2/32 := by linarith [sq_nonneg (R-20)]

theorem cube_tilt (R : ℝ) :
    R^2/40-1/8 ≤ (R-1)^2/32 := by linarith [sq_nonneg (R-5)]

theorem young_scaling :
    (15:ℝ)/32+1/32 = 1/2 ∧ (1:ℝ)/2+31/32 = 1+15/32 ∧
    ((1:ℝ)-6/32)/2+(6/32)/3 = 15/32 := by norm_num

theorem inner_contraction (r : ℝ) (hr : r ≤ 1/3) :
    1 ≤ 12*(1-2.75*r) := by linarith

theorem moment_interpolation :
    ((7:ℝ)/8)/2+((1:ℝ)/8)/4 = 15/32 := by norm_num

theorem spectral_rate (L : ℝ) (h : 5200 ≤ L) :
    57*2.31 < L^2*(1/147200-1/600000) := by
  linarith [sq_nonneg (L-5200)]

theorem inverse_cost :
    (15:ℝ)*(1/3)^2/4*(3/2+(1+1/3)/16) /
      (1-(1/3)^2*(1+3*16/8)) < 3 := by norm_num

theorem inverse_heat_ratio (K : ℝ) (h : 7/4 ≤ K) :
    1+K ≤ (11/7)*K := by linarith

theorem support_identity (a j : ℝ) :
    (1-a)*j/2+(1+a)*j/2 = j := by ring

theorem product_lower (a b A B R g : ℝ) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hg : 0 ≤ g) (hb : R-g*a ≤ b) (hB : R-g*A ≤ B) :
    (a+A)/2*(R-g*((a+A)/2)) ≤ (a*B+A*b)/2 := by
  linarith [mul_le_mul_of_nonneg_left hB ha, mul_le_mul_of_nonneg_left hb hA,
            mul_nonneg hg (sq_nonneg (a-A))]

theorem cross_product (a A b B : ℝ) :
    2*((a+A)/2)*((b+B)/2)-(a*b+A*B)/2 = (a*B+A*b)/2 := by ring

theorem source_quadratic (c f a p v R g : ℝ) :
    p*c-(2-v)*c^2-c*(R-g*c)+f*(p+2+2*(v-1)*c-2*(R-g*c))+(v+a)*f^2
    = (g-2+v)*c^2+(p+2*f*(v-1+g)-R)*c+f*(p+2-2*R)+(v+a)*f^2 := by ring

theorem envelope_comparison (e c f M L : ℝ) (hf : 0 ≤ f)
    (he : L ≤ e) (hm : c*L ≤ M) :
    -M-2*f*e ≤ -c*L-2*f*L := by
  linarith [mul_le_mul_of_nonneg_left he hf]

theorem source_endpoint (a b c Q t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 1) :
    a*(t*Q)^2+b*(t*Q)+c ≤ t*(a*Q^2+b*Q+c)+(1-t)*c := by
  linarith [mul_nonneg (mul_nonneg ha (sq_nonneg Q))
                         (mul_nonneg ht (sub_nonneg.mpr hu))]

theorem quadratic_vertex (a b c x y : ℝ) (ha : a ≤ 0) (hy : 2*a*y+b=0) :
    a*x^2+b*x+c ≤ a*y^2+b*y+c := by
  linarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (x-y)),
            congrArg (fun z : ℝ => z*(x-y)) hy]

theorem heat_margin (f : ℝ) (hf : f < 0.019) :
    f ≤ 0.020 := by linarith

theorem quotient_equation (A B P c e : ℝ) (hp : P=A-B) :
    -e*A-c*B = -(c+e)*A+c*P := by rw [hp]; ring

theorem mixed_young (x y : ℝ) :
    -2*x*y ≤ 0.015*y^2+x^2*200/3 := by
  linarith [sq_nonneg (x+0.015*y)]

theorem quotient_sign (p c e f m ν χ d : ℝ) :
    2*(c+f)*(c+e)-m-p*(c+f)-2*f+χ-d*f^2-ν*(c+f)^2 =
    χ-(p*c-(2-ν)*c^2-(2*c*e-m)+f*(p+2+2*(ν-1)*c-2*e)+(ν+d)*f^2) := by ring

theorem time_concavity (x y b t : ℝ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*x+t*(x+y-b) ≤ x+y*t-b*t^2 := by
  linarith [mul_nonneg hb (mul_nonneg ht (sub_nonneg.mpr hu))]

theorem time_expansion (v V w a y z e : ℝ) (ha : a=z+y) :
    V*w*a^2+2*v*a*y-e*v*y^2 =
    V*w*z^2+(V*w+v)*(2*y*z)+(V*w+(2-e)*v)*y^2 := by rw [ha]; ring

theorem integral_derivative (s F I zF' I' : ℝ)
    (hF : zF' = -F+s*I) (hI : I'=I-F) :
    F+zF'-s*I' = s*F := by rw [hF,hI]; ring

theorem integral_ode (s F I z zF' : ℝ) (h : zF' = -F+s*I) :
    s*zF'+(1-z)*(s*F)+s*(z*F-s*I)=0 := by rw [h]; ring

theorem logarithmic_jump (s a M I : ℝ)
    (ha : 0 ≤ a) (hs : 0 < s) (hm : 1 ≤ M) (hi : 0 ≤ I) (h : s*a*I < a-s) :
    s*M < a*(M-s*I) := by
  have h1 : 0 ≤ a-s := by linarith [mul_nonneg (mul_nonneg hs.le ha) hi]
  linarith [mul_nonneg h1 (sub_nonneg.mpr hm)]

theorem high_residual (k e t s : ℝ) :
    -(k*t+e/2)^2-e/2+(1+e)*(k*t+e/2)+(k*t)^2-k*(1+2*s)*t
       = -2*k*s*t + e^2/4 := by ring

theorem low_residual (k e t x b : ℝ) :
    -(-k*t+1-e)^2+(1-e)-e*(-k*t+1-e)+t^2-e*t+(k^2-1)*x*t^2-b*x*t
      = t*(k*(2-e)-e-b*x-(k^2-1)*t*(1-x)) := by ring

theorem lower_join_bound (k h e b t x : ℝ)
    (hb : 0 ≤ b) (hk : 1 ≤ k^2) (ht : 0 ≤ t) (hu : t ≤ h)
    (hx : 0 ≤ x) (hy : x ≤ 1) :
    k*(2-e)-e-b-(k^2-1)*h ≤ k*(2-e)-e-b*x-(k^2-1)*t*(1-x) := by
  linarith [mul_nonneg hb (sub_nonneg.mpr hy),
            mul_nonneg (sub_nonneg.mpr hk)
              (show 0 ≤ h-t+t*x by linarith [mul_nonneg ht hx])]

theorem ground_square (w y g Y G : ℝ) :
    w*(g*Y-y*G)^2 = w*g^2*Y^2-2*w*g*y*Y*G+w*y^2*G^2 := by ring

theorem radial_integral (x : ℝ) :
    x*x-x^2/2 = x^2/2 := by ring

theorem charge_majorant (x p : ℝ) :
    (2*x+p)^2 ≤ 8*x^2+2*p^2 := by linarith [sq_nonneg (2*x-p)]

theorem final_margins :
    (1.38:ℝ)-1.37-8*0.000868=0.003056 ∧
    (0.0175:ℝ)-0.015-2*0.000868=0.000764 := by norm_num

theorem closure (A P X C : ℝ) (ha : 0 ≤ A) (hp : 0 ≤ P)
    (hx : X ≤ 8*A+2*P)
    (hq : 1.38*A-2*C-0.015*P ≤ 0)
    (ht : -0.000868*X ≤ 1.37*A-2*C-0.0175*P) :
    A=0 ∧ P=0 := by
  constructor <;> linarith

end DoublingContrast

#print axioms DoublingContrast.charge_derivative
#print axioms DoublingContrast.gaussian_operator
#print axioms DoublingContrast.gaussian_tail
#print axioms DoublingContrast.delay_decay
#print axioms DoublingContrast.delay_split
#print axioms DoublingContrast.heat_completion
#print axioms DoublingContrast.stopped_completion
#print axioms DoublingContrast.rate_pair
#print axioms DoublingContrast.rate_square
#print axioms DoublingContrast.reaction_change
#print axioms DoublingContrast.diffusion_remainder
#print axioms DoublingContrast.first_square
#print axioms DoublingContrast.second_square
#print axioms DoublingContrast.rate_gap_low
#print axioms DoublingContrast.rate_gap_high
#print axioms DoublingContrast.tilt_square
#print axioms DoublingContrast.tilt_coercivity
#print axioms DoublingContrast.tilt_absorption
#print axioms DoublingContrast.kernel_decay
#print axioms DoublingContrast.ball_tilt
#print axioms DoublingContrast.cube_tilt
#print axioms DoublingContrast.young_scaling
#print axioms DoublingContrast.inner_contraction
#print axioms DoublingContrast.moment_interpolation
#print axioms DoublingContrast.spectral_rate
#print axioms DoublingContrast.inverse_cost
#print axioms DoublingContrast.inverse_heat_ratio
#print axioms DoublingContrast.support_identity
#print axioms DoublingContrast.product_lower
#print axioms DoublingContrast.cross_product
#print axioms DoublingContrast.source_quadratic
#print axioms DoublingContrast.envelope_comparison
#print axioms DoublingContrast.source_endpoint
#print axioms DoublingContrast.quadratic_vertex
#print axioms DoublingContrast.heat_margin
#print axioms DoublingContrast.quotient_equation
#print axioms DoublingContrast.mixed_young
#print axioms DoublingContrast.quotient_sign
#print axioms DoublingContrast.time_concavity
#print axioms DoublingContrast.time_expansion
#print axioms DoublingContrast.integral_derivative
#print axioms DoublingContrast.integral_ode
#print axioms DoublingContrast.logarithmic_jump
#print axioms DoublingContrast.high_residual
#print axioms DoublingContrast.low_residual
#print axioms DoublingContrast.lower_join_bound
#print axioms DoublingContrast.ground_square
#print axioms DoublingContrast.radial_integral
#print axioms DoublingContrast.charge_majorant
#print axioms DoublingContrast.final_margins
#print axioms DoublingContrast.closure

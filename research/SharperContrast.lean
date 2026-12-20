import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Algebraic implications in Sharper-Contrast.tex. The Gaussian comparisons,
   derivative limit, PDE estimates and spectral arguments remain analytic. -/
namespace SharperContrast

theorem contact_poly (z : ℝ) :
    (z-2)^2-4*(z-2)-z = (z-9/2)^2-33/4 := by
  ring

theorem first_branch (w : ℝ) :
    7/10*w^2+28/10*w+968/100-98/10*(1+w/4) < w^2 := by
  nlinarith only [sq_nonneg (12*w-7)]

theorem end_parabola (x : ℝ) :
    0 < 45/100-23/100*x+x^2/2 := by
  nlinarith only [sq_nonneg (100*x-23)]

theorem truncated_square {m : ℝ} (h : 13/10 < m) :
    21/4+33/4-2*m < 109/10 := by
  linarith only [h]

theorem first_contact {r u : ℝ} (h : 0 ≤ r) (hr : r ≤ 3/11)
    (hu : u ≤ 109/10) : -3+r*u < 0 := by
  linarith only [hr, mul_le_mul_of_nonneg_left hu h]

theorem weighted_cell {m a b : ℝ} (ha : b ≤ 80*a/10^51)
    (hm : a ≤ 10^46*m) : b ≤ 8*m/10000 := by
  linarith only [ha, hm]

theorem localized_energy {E x : ℝ} (h : E^2 ≤ 80*x+E^2/2) :
    E^2 ≤ 160*x := by
  linarith only [h]

theorem energy_decay {e f x : ℝ} (he : 160^2 ≤ e)
    (hf : e ≤ 160*f) (hx : x ≤ -2*f+140) : x ≤ -e/160 := by
  linarith only [he, hf, hx]

theorem delay_cost :
    (2:ℝ)*(320+3*40+4)+7^2 ≤ 1000 := by norm_num

theorem negative_energy {x r y a : ℝ} (h : x^2 ≤ a+r*x*y) :
    x^2 ≤ 2*a+r^2*y^2 := by
  nlinarith only [h, sq_nonneg (x-r*y)]

theorem complement_square (s u v : ℝ) :
    -s*v^2 ≤ (1-s)*((u-v)^2-s*u^2) := by
  nlinarith only [sq_nonneg ((1-s)*u-v)]

theorem stopped_cost {s x v z : ℝ}
    (h : (1-s)*x ≤ s*(v-x)+(1-s)*z) :
    x ≤ s*v+(1-s)*z := by
  linarith only [h]

theorem fraction_rounding :
    (42:ℝ)/1000+(3/11)^2+1000/10^10*65536+16/10000 < 13/100 ∧
    (98:ℝ)/100/62 > 1/64 ∧ (2:ℝ)/100 > 1/64 := by norm_num

theorem outside_gaussian (x : ℝ) :
    -(x-1)^2/14 ≤ 1-x^2/16-x^2/256 := by
  nlinarith only [sq_nonneg (9*x-128)]

theorem rate_decay : (9:ℝ)/512-1/60 > 1/3840 := by norm_num

theorem corrected_product {p q g : ℝ}
    (h : g ≤ (p^2+q^2)/4) :
    g ≤ ((p+q)/2)^2/2+((p-q)/2)^2/2 := by
  nlinarith only [h]

theorem first_square {r x f z : ℝ} (h : r^2+z ≤ r*(x-f)) :
    r*x+z ≤ (x-f/2)^2 := by
  nlinarith only [h, sq_nonneg (r-x+f/2)]

theorem second_square {r x f z a : ℝ} (h : r^2+z ≤ r*(x+a+f)) :
    -r*x+z ≤ (a+f)^2/4 := by
  nlinarith only [h, sq_nonneg (2*r-a-f)]

theorem density_reserve {s n u : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : u^2 ≤ n^2) :
    (1+s)*n^2/2-3/7*u^2-3/16*s^2*n^2 ≥ n^2/14 := by
  have hm : 0 ≤ (s-s^2)*n^2 := by
    exact mul_nonneg (by nlinarith only [hs, hs']) (sq_nonneg n)
  nlinarith only [hm, hu, mul_nonneg hs (sq_nonneg n)]

theorem tilt_square (n v : ℝ) :
    404/100*n*v-159*v^2 ≤ (202/100)^2*n^2/159 := by
  nlinarith only [sq_nonneg (159*v-202/100*n)]

theorem tilt_margin :
    (33:ℝ)/1000 < 1/14-(202/100)^2/159-(404/100)/318 := by norm_num

theorem backward_absorb {n a : ℝ} (ha : 0 ≤ a)
    (h : 33/1000*n^2 ≤ 224/100*n*a+a^2/4) : n ≤ 80*a := by
  by_contra! h'
  have ht : 0 < n-80*a := by linarith only [h']
  nlinarith only [h, mul_pos ht ht, mul_nonneg ht.le ha, sq_nonneg a]

theorem interpolation_weights :
    (13:ℝ)/28 = (1-3/14)/2+(3/14)/3 ∧
    (13:ℝ)/28 = 6/7/2+1/7/4 ∧
    (3:ℝ)/11*(32/10) ≤ 1-1/8 := by norm_num

theorem dyadic_exponent :
    3840*28 = 107520 ∧ 16*6000 < 107520 ∧
    45*7+92 < 59*7 ∧ 4300^2 > 100*107520 := by norm_num

theorem covariance_integral :
    (10:ℝ)*8600^4/2+20*(4*645120)^2 < 4*10^16 := by norm_num

theorem matrix_direction (α a : ℝ) :
    α^3+α*(a+2/3*(1-α^2))*(3/2)-3/2*α*a = α := by ring

theorem matrix_margin :
    0 < 1-(3/11:ℝ)^2*(1+3*27/8) ∧
    26*(3/11:ℝ)^2/4*(3/2+(1+3/11)/27) <
        44/10*(1-(3/11)^2*(1+3*27/8)) ∧
    2*(44/10:ℝ)/(1+44/10) < 33/20 := by norm_num

theorem quotient_constants :
    let Q : ℝ := 105/10000
    let p : ℝ := 1+1/100000
    let η : ℝ := 6/100
    let l : ℝ := 805/1000
    108/100+Q/η ≤ 127/100 ∧ p+2*Q ≤ 127/100*l ∧
    (p+Q)^2/(4*(2*l-1))+108/100*Q+Q^2/η ≤ 44/100 ∧
    (3/2+η/2)/(3/2-l-η/2) ≤ (152/100)^2 := by norm_num

theorem join_slope :
    let ε : ℝ := 1/10^5
    let k : ℝ := 905/1000
    (1+(1-k+ε)/10^8)/(1001/1000) ≤ 1-ε/2 ∧
    k*(2-ε)-ε > 0 ∧ 2*k-(1-k+ε) > 0 := by norm_num

/-- The inner comparison after multiplication by the square of time. -/
theorem inner_weight (k ε t z : ℝ) :
    -((1-ε)*(-ε)-2*k*(1-ε)*t+k^2*t^2)
       -ε*(1-ε-k*t)+(1-(1-k^2)*z)*t^2-ε*t =
    (k*(2-ε)-ε)*t+(1-k^2)*(1-z)*t^2 := by ring

/-- Outside the join the conjugation removes the singular first derivative. -/
theorem outer_weight (k ε t v w z : ℝ) :
    -(z-2*(k*t+ε/2)*w+((k*t+ε/2)^2+ε/2)*v)
      -(1+ε)*(w-(k*t+ε/2)*v)+(k^2*t^2-(1+ε)*t)*v =
    2*k*t*w-(w+z)-(1-k+ε)*t*v+ε^2/4*v := by ring

theorem tangent_log {x y b : ℝ} (h : y ≤ x-1) (hb : 0 ≤ b) :
    0 ≤ b*x-b-b*y := by
  linarith only [mul_le_mul_of_nonneg_left h hb]

theorem radial_cost :
    (2001:ℝ)/1000*(1/10^8)^2*(4*10^16)/(32*(314/100)^2*(5/4)^2) <
       17/1000 := by norm_num

theorem feedback {p y x : ℝ}
    (hs : (1-(905/1000)^2)*p ≤ (3/11)^2*(y+(17/1000)*x))
    (hy : y ≤ (152/100)^2*p) (hx : x ≤ p+y) :
    p ≤ 98/100*p := by
  linarith only [hs, hy, hx]

theorem force_zero {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 98/100*p) : p = 0 := by
  linarith only [hp, h]

#print axioms contact_poly
#print axioms first_branch
#print axioms end_parabola
#print axioms truncated_square
#print axioms first_contact
#print axioms weighted_cell
#print axioms localized_energy
#print axioms energy_decay
#print axioms delay_cost
#print axioms negative_energy
#print axioms complement_square
#print axioms stopped_cost
#print axioms fraction_rounding
#print axioms outside_gaussian
#print axioms rate_decay
#print axioms corrected_product
#print axioms first_square
#print axioms second_square
#print axioms density_reserve
#print axioms tilt_square
#print axioms tilt_margin
#print axioms backward_absorb
#print axioms interpolation_weights
#print axioms dyadic_exponent
#print axioms covariance_integral
#print axioms matrix_direction
#print axioms matrix_margin
#print axioms quotient_constants
#print axioms join_slope
#print axioms inner_weight
#print axioms outer_weight
#print axioms tangent_log
#print axioms radial_cost
#print axioms feedback
#print axioms force_zero

end SharperContrast

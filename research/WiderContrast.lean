import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar estimates used in Wider-Contrast.tex. Inputs such as the kernel
   identity, differentiation, interpolation, and integrations are not formalized. -/
namespace WiderContrast

theorem first_contact_poly (z : ℝ) :
    (z-2)^2-3*(z-2)-z = (z-4)^2-6 := by
  ring

theorem strict_contact {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/5) (h : u < 10) :
    -2+r*u < 0 := by
  rcases hr.eq_or_lt with h0|hp
  · rw [← h0]
    norm_num
  · linarith only [hr', mul_lt_mul_of_pos_left h hp]

theorem retained_mass {m a h : ℝ} (ha : a ≤ 2000*h)
    (hm : h ≤ 10^13*m) (hp : 0 ≤ m) :
    3*m/10 ≤ m/3-a/10^19 := by
  linarith only [ha, hm, hp]

/-- No lower bound on the central mass except positivity is used here. -/
theorem retained_volume {x m : ℝ} (hm : 0 < m)
    (hc : 4*(31/10)^2*(1/128)*(1/64)*(3*m/10)^2 ≤ x*m^2) :
    4/10^4 < x := by
  apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
  linarith only [hc, mul_pos hm hm]

theorem child_ratio {parent child initial shifted : ℝ}
    (ha : parent ≤ 2000*initial) (hb : initial ≤ 400*shifted)
    (hc : shifted ≤ 3*10^13*child) (hd : 0 ≤ child) :
    parent/10^20 ≤ child := by
  linarith only [ha, hb, hc, hd]

theorem stop_step {old parent child : ℝ} (ha : old/10^19 ≤ parent)
    (hb : parent/10^20 ≤ child) : old/10^39 ≤ child := by
  linarith only [ha, hb]

/-- Exact split of the squared terms and the reserve. -/
theorem square_split (c e θ : ℝ) :
    (1+θ)/2*(c+e)^2-(2+θ)^2*e^2/12-θ^2*c^2/8-(c+e)^2/6 =
    (1/3+θ/2-θ^2/8)*c^2 + (2/3+θ)*c*e + θ*(2-θ)*e^2/12 := by
  ring

theorem density_reserve {c e θ : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    (c+e)^2/6 ≤ (1+θ)/2*(c+e)^2-(2+θ)^2*e^2/12-θ^2*c^2/8 := by
  rw [← sub_nonneg, square_split]
  have h0 : 0 ≤ (1:ℝ)/3+θ/2-θ^2/8 := by
    nlinarith only [ht, mul_nonneg ht (sub_nonneg.mpr ht')]
  exact add_nonneg
    (add_nonneg (mul_nonneg h0 (sq_nonneg c))
      (mul_nonneg (mul_nonneg (by linarith only [ht]) hc) he))
    (div_nonneg (mul_nonneg (mul_nonneg ht (by linarith only [ht'])) (sq_nonneg e))
      (by norm_num))

theorem adjoint_close {n f : ℝ} (hf : 0 ≤ f)
    (h : n^2/10 ≤ 9/4*n*f+f^2/4) : n ≤ 24*f := by
  by_contra! h'
  have hp : 0 < 2*n+3*f := by linarith
  nlinarith only [h, sq_nonneg f, mul_pos (sub_pos.mpr h') hp]

theorem tilt_cost (x : ℝ) :
    -x^2/32768+x/8192 ≤ -x^2/65536+1/4096 := by
  linarith only [sq_nonneg (x-4)]

theorem holder_exponent {p : ℝ} (hp : 2 ≤ p) :
    4*10^8*max 48 (2*p) ≤ 10^10*p := by
  rcases le_total 48 (2*p) with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem inverse_parameters :
    (1+3*(55:ℝ)/8)/25 ≤ (14/15)^2 ∧
    15*((8:ℝ)/5)*54/(4*25) ≤ 13 ∧
    2*(7*(5:ℝ)/4)^2 ≤ 13^2 := by
  norm_num

theorem potential_bound :
    let b : ℝ := 13*(141/200)^27
    40*b^2+4*b+1/10^5 ≤ 1/200 := by
  norm_num

theorem quotient_parameters :
    let p : ℝ := 1+1/4096
    let η : ℝ := 1/50
    let lambda0 : ℝ := 722/1000
    let Q : ℝ := 1/200
    11/10+Q/η ≤ 7/5 ∧ p+2*Q ≤ 7/5*lambda0 ∧
    (p+Q)^2/(4*(2*lambda0-1))+11/10*Q+Q^2/η ≤ 1 ∧
    (3/2+η/2)/(3/2-lambda0-η/2) ≤ (1405/1000)^2 := by
  norm_num

/-- Row factor in the symmetric Schur estimate after clearing v. -/
theorem schur_row {v a : ℝ} (h : 1-a ≤ v*(1+a)) :
    (v+1)*(1-a) ≤ 2*v := by
  linarith only [h]

theorem time_square :
    (101:ℝ)/100*((196/5)/4+2) ≤ (346/100)^2 := by
  norm_num

theorem early_term :
    (6:ℝ)/25*(3*10^29)*(1001/1000)*(1/10^17)^2 /
    (16*9*(1/4096)*(2*(1-1/10^17))^4) ≤ (1/250)^2 := by
  norm_num

theorem contraction {x y p r : ℝ} (hr : 0 ≤ r)
    (hy : y ≤ 1405/1000*p) (hp : p ≤ 692/1000*y + r/250)
    (hx : x ≤ y+p) : x ≤ 2/5*r := by
  linarith only [hr, hy, hp, hx]

theorem force_zero {s : ℝ} (hs : 0 ≤ s) (h : s ≤ (2/5)^2*s) :
    s = 0 := by
  linarith only [hs, h]

end WiderContrast

#print axioms WiderContrast.first_contact_poly
#print axioms WiderContrast.strict_contact
#print axioms WiderContrast.retained_mass
#print axioms WiderContrast.retained_volume
#print axioms WiderContrast.child_ratio
#print axioms WiderContrast.stop_step
#print axioms WiderContrast.square_split
#print axioms WiderContrast.density_reserve
#print axioms WiderContrast.adjoint_close
#print axioms WiderContrast.tilt_cost
#print axioms WiderContrast.holder_exponent
#print axioms WiderContrast.inverse_parameters
#print axioms WiderContrast.potential_bound
#print axioms WiderContrast.quotient_parameters
#print axioms WiderContrast.schur_row
#print axioms WiderContrast.time_square
#print axioms WiderContrast.early_term
#print axioms WiderContrast.contraction
#print axioms WiderContrast.force_zero

import Std
/-!
# Algebra of the mixed Gaussian kernel

The determinant and numerator identities hold in every commutative ring.
Here U,V satisfy qU = 1−x, qV = 1+y and q = 1+xy in the expansion theorem.
The sign check uses m = 2l+1 and n = 2h+2, so h starts at zero.
-/
open Lean.Grind
namespace AB
variable {R : Type} [CommRing R]

def K (i j k U V : R) := i*j + k*(i*U + j*V)
def H (k U V : R) := k*k*U*V
def D (i j k x y U V : R) :=
  (1+i*x)*(1+j*y) + k*(x*V*(1+j*y) + y*U*(1+i*x))
def P (a b c u v : R) := 1+u*a+v*b+u*v*c

theorem diagonal (i j k x y U V u v : R) :
    (1 + u*x*(i+k*V))*(1 + v*y*(j+k*U)) - u*v*x*y*H k U V =
    P (x*(i+k*V)) (y*(j+k*U)) (x*y*K i j k U V) u v := by
  unfold P H K
  grind

theorem atOne (i j k x y U V : R) :
    P (x*(i+k*V)) (y*(j+k*U)) (x*y*K i j k U V) 1 1 = D i j k x y U V := by
  unfold P K D
  grind

theorem product (a b c u v : R) :
    (a+v*c)*(b+u*c) = c*P a b c u v + (a*b-c) := by
  unfold P
  grind

theorem mixedNumerator (i j k x y U V : R) :
    let a := x*(i+k*V)
    let b := y*(j+k*U)
    let c := x*y*K i j k U V
    let p := D i j k x y U V
    15*(a+c)*(b+c) - 6*c*p = 3*x*y*(3*K i j k U V*p+5*H k U V) := by
  dsimp only
  unfold K H D
  grind

/-- The quadratic coefficient uses 1+i*x+k, with the final k independent of x. -/
theorem ellipse (i j k x y U V : R)
    (hU : (1+x*y)*U = 1-x) (hV : (1+x*y)*V = 1+y) :
    let d0 := 1+(i+k)*x
    let d1 := j*d0 + x*(1+i*x)+ k*(1+i*x*(1-x))
    let d2 := j*x*(1+i*x+k)
    (1+x*y)*D i j k x y U V = d0+d1*y+d2*y*y := by
  dsimp only
  unfold D
  grind

/-- The Hermite parity and the power of −1 in the Wick coefficient. -/
theorem weights (l h k : Nat) (hk₁ : k ≤ 2*l+1) (hk₂ : k ≤ 2*h+2) :
    let i := 2*l+1-k
    let j := 2*h+2-k
    (i+j)%2 = 1 ∧ (l+h+(i+j-1)/2)%2 = (k+1)%2 := by
  dsimp only
  omega
#print axioms diagonal
#print axioms atOne
#print axioms product
#print axioms mixedNumerator
#print axioms ellipse
#print axioms weights

end AB

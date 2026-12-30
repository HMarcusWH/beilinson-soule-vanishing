module

public import Research.RawFaces

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.RawLift


variable {G V X : Type*} [AddCommGroup G] [AddCommGroup V]
variable (f : G → V)

def fifteen (a c b d p g : G) : V :=
  f (a-b) + f (a-d) + f (c-b) + f (c-d)
  + f (b-p) + f (b-g) + f (d-p) + f (d-g)
  + f (p-a) + f (p-c) + f (g-a) + f (g-c)
  + f (p+g-(b+d)) + f (a+c-(p+g)) + f (b+d-(a+c))

theorem five_triangles (odd : ∀ s, f (-s) = -f s) (a c b d p g : G) :
    tri f (a+c) (b+d) (p+g) - tri f c b g + tri f d a g -
      tri f d p c + tri f a p b = fifteen f a c b d p g := by
  unfold tri fifteen
  rw [turn f odd (b+d) (a+c),turn f odd (a+c) (p+g),turn f odd g b,
    turn f odd d a,turn f odd g d,turn f odd c p,turn f odd a p,turn f odd b a]
  abel

theorem normalized_fifteen (odd : ∀ s, f (-s) = -f s)
    (w : X → X → G) (r s t u v : X) (h1 : w r s = 0)
    (h2 : w r t = 0) (h3 : w r u = 0) (h4 : w r v = 0) (h5 : w s t = 0) :
    full f w r s t u v = fifteen f (w s u) (w t v) (w t u) (w s v) 0 (w u v) := by
  unfold full pent quad
  rw [← five_triangles f odd]
  simp only [h1,h2,h3,h4,h5,zero_add]
  rw [add_comm (w s v) (w t u)]

def pack (x1 x2 x3 x4 x5 x6 K : G) : V :=
  f (x1+x2-K) + f (x1+x3-K) + f (x1+x4-K) + f (x1+x5-K) + f (x1+x6-K)
  + f (x2+x3-K) + f (x2+x4-K) + f (x2+x5-K) + f (x2+x6-K)
  + f (x3+x4-K) + f (x3+x5-K) + f (x3+x6-K)
  + f (x4+x5-K) + f (x4+x6-K) + f (x5+x6-K)

theorem pack_fifteen (a c b d p g : G) :
    pack f a c (a+c+b-(p+g)) (a+c+d-(p+g)) (b+d+p-(p+g)) (b+d+g-(p+g))
      (a+c+b+d-(p+g)) = fifteen f a c b d p g := by
  let k := a+c+b+d-(p+g)
  let x := a+c+b-(p+g)
  let y := a+c+d-(p+g)
  let z := b+d+p-(p+g)
  let t := b+d+g-(p+g)
  change pack f a c x y z t k = _
  unfold pack fifteen
  have E1 : a+c-k=p+g-(b+d) := by dsimp [k];abel
  have E2 : a+x-k=a-d := by dsimp [x,k];abel
  have E3 : a+y-k=a-b := by dsimp [y,k];abel
  have E4 : a+z-k=p-c := by dsimp [z,k];abel
  have E5 : a+t-k=g-c := by dsimp [t,k];abel
  have E6 : c+x-k=c-d := by dsimp [x,k];abel
  have E7 : c+y-k=c-b := by dsimp [y,k];abel
  have E8 : c+z-k=p-a := by dsimp [z,k];abel
  have E9 : c+t-k=g-a := by dsimp [t,k];abel
  have E10 : x+y-k=a+c-(p+g) := by dsimp [x,y,k];abel
  have E11 : x+z-k=b-g := by dsimp [x,z,k];abel
  have E12 : x+t-k=b-p := by dsimp [x,t,k];abel
  have E13 : y+z-k=d-g := by dsimp [y,z,k];abel
  have E14 : y+t-k=d-p := by dsimp [y,t,k];abel
  have E15 : z+t-k=b+d-(a+c) := by dsimp [z,t,k];abel
  rw [E1,E2,E3,E4,E5,E6,E7,E8,E9,E10,E11,E12,E13,E14,E15]
  abel

end BeilinsonSoule.RawLift

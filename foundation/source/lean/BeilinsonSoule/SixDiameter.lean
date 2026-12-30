module

public import BeilinsonSoule.SixCocycle

/-!
Diameter normalization and the remaining four-argument formula. We
write the group law additively. A diameter is a pair x,x+o with o of
order two. The three within-pair sums on a triple of diameters are
the arguments of the symmetric two-cocycle.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Six.Halves

variable {G : Type*} [AddCommGroup G] (p : Halves G)

def diam (t : G) := t+(t+p.o)
def three (x y z : G) : Labels G := ⟨x,x+p.o,y,y+p.o,z,z+p.o⟩

theorem three_total (x y z : G) :
    total (p.three x y z) = p.diam x+p.diam y+p.diam z := by
  simp only [three,total,diam]
  abel

theorem exists_diam (a : G) : ∃ t, p.diam t = a := by
  refine ⟨p.root (a-p.o),?_⟩
  rw [diam,← add_assoc,p.twice,sub_add_cancel]

theorem crossing (x y : G) (h g : G → ℚ)
    (e : ∀ t, h (t+t)-2*(h t+h (t+p.o)) = g (t+t)) :
    h (x+y) + h (x+(y+p.o)) + h (x+p.o+y) + h (x+p.o+(y+p.o)) =
      h (p.diam x+p.diam y) - g (p.diam x+p.diam y) := by
  have a : p.diam x+p.diam y = x+y+(x+y) := by
    calc
      _ = x+y+(x+y)+(p.o+p.o) := by unfold diam; abel
      _ = _ := by rw [p.order,add_zero]
  have b : x+p.o+(y+p.o) = x+y := by rw [add_add_add_comm,p.order,add_zero]
  rw [a,b,← add_assoc x y p.o,add_right_comm x p.o y]
  linarith [e (x+y)]

theorem three_moment (x y z : G) (bal : total (p.three x y z) = 0)
    (h g : G → ℚ) (ho : ∀ x, h (-x) = -h x) (go : ∀ x, g (-x) = -g x)
    (e : ∀ t, h (t+t)-2*(h t+h (t+p.o)) = g (t+t)) :
    pairs h (p.three x y z) = g (p.diam x) + g (p.diam y) + g (p.diam z) := by
  rw [three_total] at bal
  have xy := p.crossing x y h g e
  have xz := p.crossing x z h g e
  have yz := p.crossing y z h g e
  rw [eq_neg_of_add_eq_zero_left bal,ho,go] at xy
  have hxz : p.diam x+p.diam z = -p.diam y := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_right_comm,bal]
  have hyz : p.diam y+p.diam z = -p.diam x := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm _ (p.diam x),← add_assoc,bal]
  rw [hxz,ho,go] at xz
  rw [hyz,ho,go] at yz
  simp only [pairs,three,diam] at *
  linarith

theorem normalize_diameters (b : SymCocycle G)
    (odd : ∀ x y, b.val (-x) (-y) = -b.val x y) :
    ∃ h : G → ℚ, (∀ t, h (-t) = -h t) ∧ ∀ x y z, total (p.three x y z) = 0 →
      pairs h (p.three x y z) = b.val (p.diam x) (p.diam y) := by
  obtain ⟨g,go,ge⟩ := b.integrate_odd odd
  obtain ⟨h,ho,e⟩ := p.solve_odd g go
  refine ⟨h,ho,fun x y z bal => ?_⟩
  rw [p.three_moment x y z bal h g ho go e,← ge]
  rw [three_total] at bal
  rw [eq_neg_of_add_eq_zero_left bal,go,sub_neg_eq_add]

theorem dist_odd (h : G → ℚ) (ho : ∀ t, h (-t) = -h t) (u : G) :
    p.dist h (-u) = -p.dist h u := by
  let x := p.root u
  have e : x+x = u := p.twice u
  have no : -p.o = p.o := neg_eq_of_add_eq_zero_right p.order
  have r : -x+p.o = -(x+p.o) := by rw [neg_add,no]
  rw [← e,neg_add,p.evaluate,p.evaluate,r,← neg_add,ho,ho,ho]
  ring

theorem residual_add (h : G → ℚ) (ho : ∀ t, h (-t) = -h t)
    (zero : ∀ x y z, total (p.three x y z) = 0 → pairs h (p.three x y z) = 0)
    (a b : G) : p.dist h (a+b) = p.dist h a + p.dist h b := by
  obtain ⟨x,hx⟩ := p.exists_diam a
  obtain ⟨y,hy⟩ := p.exists_diam b
  obtain ⟨z,hz⟩ := p.exists_diam (-(a+b))
  have bal : total (p.three x y z) = 0 := by
    rw [three_total,hx,hy,hz,add_neg_cancel]
  have r := p.three_moment x y z bal h (p.dist h) ho (p.dist_odd h ho)
    (fun t => (p.evaluate h t).symm)
  rw [zero x y z bal,hx,hy,hz,p.dist_odd h ho] at r
  linarith

theorem residual (h : G → ℚ) (ho : ∀ t, h (-t) = -h t)
    (zero : ∀ x y z, total (p.three x y z) = 0 → pairs h (p.three x y z) = 0) :
    ∃ k : G → ℚ, (∀ t, k (-t) = -k t) ∧ (∀ t, k (t+t) = 2*(k t + k (t+p.o))) ∧
      ∀ v, total v = 0 → pairs k v = pairs h v := by
  let d := p.dist h
  have add : ∀ a b, d (a+b) = d a + d b := p.residual_add h ho zero
  have d0 : d 0 = 0 := by simpa using add 0 0
  have do' : d p.o = 0 := by
    have e := add p.o p.o
    rw [p.order,d0] at e
    linarith
  refine ⟨fun t => h t + d t, ?_, ?_, ?_⟩
  · intro t
    dsimp only [d]
    rw [ho,p.dist_odd h ho]
    abel
  · intro t
    have a : d (t+t) = _ := p.evaluate h t
    rw [add] at a
    dsimp only
    rw [add,add,do']
    linarith
  · intro v hv
    have e := congrArg d hv
    simp only [total,add,d0] at e
    simp only [pairs,add]
    linarith

def one (s a b c d : G) : Labels G := ⟨s,s+p.o,a,b,c,d⟩

def four (h : G → ℚ) (a b c d : G) :=
  let t := a+b+c+d
  (-h t) + (h (a+b)+h (a+c)+h (a+d)+h (b+c)+h (b+d)+h (c+d)) +
    (h (p.o+(a+a)-t)+h (p.o+(b+b)-t)+h (p.o+(c+c)-t)+h (p.o+(d+d)-t))/2

theorem remaining (h : G → ℚ) (ho : ∀ t, h (-t) = -h t)
    (hd : ∀ t, h (t+t) = 2*(h t + h (t+p.o)))
    (s a b c d : G) (bal : total (p.one s a b c d) = 0) :
    pairs h (p.one s a b c d) = p.four h a b c d := by
  have hs : s+(s+p.o) = -(a+b+c+d) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [one,total,add_assoc] using bal
  have e (x : G) : h (p.o+(x+x)-(a+b+c+d)) = 2*(h (s+x)+h (s+p.o+x)) := by
    have ha : p.o+(x+x)-(a+b+c+d) = s+x+(s+x) := by
      rw [sub_eq_add_neg, ← hs]
      calc
        _ = s+x+(s+x)+(p.o+p.o) := by abel
        _ = _ := by rw [p.order,add_zero]
    rw [ha,hd,add_right_comm s x p.o]
  simp only [one,pairs,four,hs,ho,e]
  ring

end BeilinsonSoule.Six.Halves

import SlotSwap
import PassLocally

/-!
The interchange of the two middle blocks on finite sets.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]


open WeightProof.Pass

variable {H : Type} [Group H]

theorem apart_inner (a : Slot R) {b c : Slot R} (h : Apart b c) :
    Apart (times a b) (times a c) := by
  unfold Apart times
  simp only [mul_assoc, ← mul_assoc a.p a.i,a.ret,one_mul,h.1,h.2,and_self]

theorem apart_outer {a b : Slot R} (h : Apart a b) (c d : Slot R) :
    Apart (times a c) (times b d) := by
  unfold Apart times
  simp only [mul_assoc, ← mul_assoc a.p b.i, ← mul_assoc b.p a.i,h.1,h.2,
    zero_mul,mul_zero,and_self]

def Allows (u : H →* Rˣ) (e : R) (a b : Slot R) :=
  ∀ (he : e*e=e) (h : Separate e a b), ∃ g, u g = swap he h

def Seats (u : H →* Rˣ) (e : R) (S : Finset H) :=
  ∀ x ∈ S, Holds e ((u x).val-1)

def Admits (u : H →* Rˣ) (a b : Slot R) :=
  ∀ S : Finset H, ∃ e : R, e*e=e ∧ Seats u e S ∧ Allows u e a b

def Near (u : H →* Rˣ) (a b : Slot R) :=
  ∀ S : Finset H, ∃ e : R, e*e=e ∧ Seats u e S ∧ ∃ c : Slot R,
    Separate e a c ∧ Separate e c b ∧ Allows u e a c ∧ Allows u e c b

theorem near_locally {u : H →* Rˣ} (hu : Function.Injective u)
    {a b : Slot R} (h : Near u a b) {r s : H →* H}
    (hr : ∀ x, u (r x) = lift a (u x)) (hs : ∀ x, u (s x) = lift b (u x)) :
    Locally r s := by
  intro S
  obtain ⟨e,he,hS,c,hac,hcb,ha,hb⟩ := h S
  obtain ⟨v,hv⟩ := ha he hac
  obtain ⟨w,hw⟩ := hb he hcb
  refine ⟨w*v,fun x hx => hu ?_⟩
  rw [map_mul,map_mul,map_mul,hr,hs,map_mul u w v,hv,hw,mul_assoc,swap_intertwines he hac (hS x hx),
    ← mul_assoc,swap_intertwines he hcb (hS x hx),mul_assoc]

theorem swap_middle {a b : Slot R} (h : Apart a b) {e : R} (he : e*e=e)
    (x y : Rˣ) (hx : Holds e (x.val-1)) (hy : Holds e (y.val-1)) :
    let S := swap he (separate_of_apart e (apart_outer h b a))
    S * (lift a (lift a x * lift b y) * lift b (lift a x * lift b y)) =
    (lift a (lift a x * lift b x) * lift b (lift a y * lift b y)) * S := by
  let S := swap he (separate_of_apart e (apart_outer h b a))
  have h' : Apart b a := ⟨h.2,h.1⟩
  have ha := swap_fixes he (separate_of_apart e (apart_outer h b a))
    (apart_inner a h') (apart_outer h' a a) x
  have hb := swap_fixes he (separate_of_apart e (apart_outer h b a))
    (apart_outer h b b) (apart_inner b h) y
  have hg := swap_intertwines he (separate_of_apart e (apart_outer h b a)) hy
  have hs : S * lift (times b a) (x) = lift (times a b) x * S := by
    have hu : S*S=1 := Units.ext (flip_self he (separate_of_apart e (apart_outer h b a)))
    have hh := swap_intertwines he (separate_of_apart e (apart_outer h b a)) hx
    change S * _ = _ * S at hh
    calc
      _ = S * ((lift (times b a) x * S) * S) := by rw [mul_assoc,hu,mul_one]
      _ = _ := by rw [← hh,← mul_assoc,← mul_assoc,hu,one_mul]
  dsimp only
  simp only [map_mul,lift_times]
  have hc := lift_apart (apart_outer h b a) x y
  simp only [mul_assoc]
  rw [← mul_assoc (swap _ _),ha,mul_assoc,← mul_assoc (swap _ _),hg,mul_assoc _ (swap _ _),
    ← mul_assoc (swap _ _),hs,mul_assoc _ S,hb,← mul_assoc (lift (times b a) y),← hc,
    mul_assoc]

#print axioms apart_inner
#print axioms apart_outer
#print axioms near_locally
#print axioms swap_middle

end WeightProof.Socket

import PassCone

/-!
The final horizontal correction may come from the quotient. It persists under descent.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} [Group G] [Group P] [Group H] [Group J]
    {π : G →* P} {d p q : ℕ}


variable {h g u c : Box G P} {b : Box P P}


theorem correct (hu : EquivBox π u)
    (hi : ∀ y ∈ Degree P (p+1), ∀ x ∈ Degree G (q+1), u y (raw x) = h y x)
    (hs : Solved π (p+2) q (u.comp raw)) : Solved π (p+1) (q+1) h := by
  obtain ⟨c,b,hc,hb,he⟩ := hs
  let t := u - (c.flip.comp raw).flip
  have hn : EquivBox π t := sub hu (vco hc)
  have ht (y) (hy : y ∈ Degree P (p+1+1)) (x) (hx : x ∈ Degree G q) :
      t (raw y) x = b y (push π x) := by
    change u (raw y) x - c (raw y) (raw x) = _
    have hz := he y hy x hx
    rw [LinearMap.comp_apply] at hz
    rw [hz,add_sub_cancel_left]
  refine ⟨inside π t, ((inside (MonoidHom.id P) b).flip.comp raw).flip,
    inside_equiv hn,vco (inside_equiv hb),?_⟩
  intro y hy x hx
  have hr := inside_step ht y hy (raw x) (raw_degree hx)
  change u y (raw x) - c y (raw (raw x)) = _ at hr
  rw [raw_raw,map_zero,sub_zero,hi y hy x hx,← raw_push] at hr
  exact hr

theorem solved_zero (he : EquivBox π h) (hv : VClosed p 0 h)
    (hs : Function.Surjective π) : Solved π p 0 h := by
  let b : Box P P := ((h.flip.comp (send (Function.surjInv hs))).flip)
  have heq (y : Chain P) (hy : y ∈ Degree P p) (x : Chain G) (hx : x ∈ Degree G 0) :
      h y x = b y (push π x) := by
    refine eq_on_degree (h y) ((b y).comp (push π)) ?_ hx
    intro s hl
    cases s with
    | add => simp [len] at hl
    | tip a =>
      let v := Function.surjInv hs (π a)
      have ht := hv y hy (one (add v (tip a))) (one_mem_degree rfl)
      have hh : raw (one (add v (tip a))) = one (tip a) - one (tip v) := by
        rw [← cone_one,raw_cone,raw_zero (one_mem_degree rfl),map_zero,sub_zero,
          ε_one,aug,Int.cast_one,one_smul]
      rw [hh,map_sub,sub_eq_zero] at ht
      rw [LinearMap.comp_apply,push_one]
      change _ = h y (send _ _)
      rw [send_one]
      exact ht
  let b' : Box P P := (b.comp (portion p))
  let t : Box P P := (b'.flip.comp (portion 0)).flip
  refine ⟨0,t,fun _ _ _ => rfl,?_,?_⟩
  · intro a y x
    obtain ⟨g,rfl⟩ := hs a
    change b (portion p (shift (π g) y)) (portion 0 (shift (π g) x)) =
      b (portion p y) (portion 0 x)
    rw [portion_shift,portion_shift]
    let r := Function.surjInv hs
    let u := send r (portion 0 x)
    have hu : u ∈ Degree G 0 := send_degree _ (portion_mem 0 x)
    have hu' : push π u = portion 0 x := by
      change send π (send r _) = _
      rw [send_send,show (π ∘ r) = id from funext (Function.surjInv_eq hs),send_id]
    rw [← hu',← push_shift,← heq (shift (π g) (portion p y)) (send_degree _ (portion_mem _ _)) (shift g u)
      (send_degree _ hu),← heq _ (portion_mem _ _) _ hu,he]
  intro y hy x hx
  change _ = 0 + b (portion p y) (portion 0 (push π x))
  rw [zero_add,portion_eq hy,portion_eq (show push π x ∈ Degree P 0 from send_degree _ hx)]
  exact heq _ hy _ hx

#print axioms correct
#print axioms solved_zero

end WeightProof.Pass

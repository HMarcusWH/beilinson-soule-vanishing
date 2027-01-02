import FrameOrbit
import FrameHorizontal
import FrameDegree

/-!
A direct descent without a spectral sequence. Each correction is
natural and makes the primitive horizontally closed on the required degree.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V}

def adjust (g b : Row G V) : Row G V := fun L => g L - (b L).comp raw

theorem natural_adjust (hn : Natural B g) {b : Row G V} (hb : Natural B b) :
    Natural B (adjust g b) := by
  intro a L x
  have he : raw (shift a x) = shift a (raw x) := raw_send _ _
  rw [adjust,adjust,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,he,hn a L _,hb a L _]

theorem adjust_integrates (he : Integrates B p q h g) (b : Row G V) :
    Integrates B p q h (adjust g b) := by
  intro L hL x hx
  rw [adjust,LinearMap.sub_apply,LinearMap.comp_apply,raw_raw,map_zero,sub_zero]
  exact he _ hL x hx

omit [Group G] in
theorem adjust_faces (g b : Row G V) (x : Chain G) (L : List V) :
    faces (adjust g b) L x = faces g L x - faces b L (raw x) := by
  rw [faces_at,faces_at,faces_at]
  exact faces_sub (fun K => g K x) (fun K => b K (raw x)) L

theorem erase_step (hr : room B d) (hp : p+1 ≤ d)
    (hn : Natural B g) (he : Integrates B p (q+1) h g)
    (het : Erases B (p+1) q (faces g)) :
    Erases B p (q+1) h := by
  obtain ⟨t,ht,hf,hi⟩ := het
  obtain ⟨μ,hμ⟩ := generic_eval hr
  refine erase_at (natural_adjust hn (natural_insert μ ht)) (adjust_integrates he _) ?_
  intro K hK x hx
  rw [adjust_faces,faces_insert hμ hp hf hK,hi _ hK x hx,sub_self]

theorem erase (hr : room B d) (hs : Exchanges B d)
    (hp : 0 < p) (hd : p+q=d) (hh : Flat B p h)
    (hn : Natural B g) (hg : Skew B p g) (he : Integrates B p (q+1) h g) :
    Erases B p (q+1) h := by
  induction q generalizing p h g with
  | zero =>
    obtain ⟨L,hL,ht⟩ := hs (p+1) 0 (by omega) (by omega)
    obtain ⟨b,_,_,hb⟩ := integrate_swap hL (by omega) ht (natural_faces hn)
      (skew_faces hg) (closed_faces hh he hL.1)
    refine erase_at hn he ?_
    intro K hK x hx
    rw [← hb K hK x hx,raw_zero hx,map_zero]
  | succ q ih =>
    obtain ⟨L,hL,ht⟩ := hs (p+1) (q+1) (by omega) (by omega)
    obtain ⟨b,hb,hb',hi⟩ := integrate_swap hL (by omega) ht (natural_faces hn)
      (skew_faces hg) (closed_faces hh he hL.1)
    exact erase_step hr (by omega) hn he (ih (p := p+1) (by omega) (by omega)
      (fun K _ => faces_sq g K) hb hb' hi)

#print axioms natural_adjust
#print axioms adjust_integrates
#print axioms adjust_faces
#print axioms erase_step
#print axioms erase

end WeightProof.Frame

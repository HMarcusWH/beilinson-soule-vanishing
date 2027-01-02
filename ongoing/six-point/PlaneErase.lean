import PlaneTriangle
import RayOrbit

/-!
Two ways to annihilate a stabilizer obstruction. An exchange may centralize a subgroup carrying the homology. Alternatively insert one more point fixed by that subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open WeightProof.Shear

variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}
  {K U : Subgroup G} {x : Chain G} {a b : V} {u : G}

variable {D T : Subgroup G} {τ : G →* G} {c : V}
variable {φ : G →* G} {r : Form G} {J : List V}

def Passes (B : Design G V) (q : ℕ) (h : Row G V) (L : List V) :=
  Kills (fixers B L) q (h L)

theorem passes_perm (hs : Signed h) (hp : J.Perm L) (hk : Passes B q h L) :
    Passes B q h J := kills_perm hs hp hk

theorem passes_move (hn : Natural B h) (hm : move B u L = J) (hk : Passes B q h L) :
    Passes B q h J := kills_move hn hm hk

theorem passes_central (hf : Natural B h) (hc : Closed d (h L))
    (hm : Carries (fixers B L) D d) (he : h (move B u L) = -h L)
    (ht : ∀ a ∈ D, a*u = u*a) : Passes B d h L := by
  have hi := natural_fixed hf L
  have hi' : Fixed D (h L) := by
    obtain ⟨hl,_⟩ := hm
    exact fun a ha => hi _ (hl ha)
  have ha : Acts u (MonoidHom.id D) := by
    intro a
    rw [mul_assoc,ht a.val a.prop,inv_mul_cancel_left]
    rfl
  refine carries_kills hm hi hc (kills_swap ha (LinearMap.ext fwd_id) hc hi' ?_)
  intro x
  have hh := hf u L x
  rw [he,LinearMap.neg_apply] at hh
  linarith

theorem carries_self (K : Subgroup G) (d : ℕ) : Carries K K d := by
  refine carries_end le_rfl (MonoidHom.id _) (fun a => a.prop) ?_
  exact LinearMap.ext fwd_id

theorem passes_exchange (hf : Natural B h) (hs : Signed h) (hc : Closed d (h (a::b::L)))
    (hm : Carries (fixers B (a::b::L)) D d) (he : move B u (a::b::L) = b::a::L)
    (ht : ∀ z ∈ D, z*u = u*z) : Passes B d h (a::b::L) :=
  passes_central hf hc hm (by rw [he];exact hs [] a b L) ht

omit [Group G] in
theorem cone_zero {M : Type} [AddCommGroup M] {t : List V → M}
    (ht : faces t (a::L) = 0)
    (he : ∀ I : List V, I.Sublist L → I.length+1 = L.length → t (a::I) = 0) :
    t L = 0 := by
  rwa [faces,faces_zero (h := fun K => t (a::K)) he,sub_zero] at ht

theorem passes_cone (hf : Natural B h) (hc : Closed d (h L))
    (hm : Carries (fixers B L) D d) (ha : ∀ z ∈ D, B.act z a = a)
    (ht : faces h (a::L) = 0)
    (he : ∀ I : List V, I.Sublist L → I.length+1 = L.length → Passes B d h (a::I)) :
    Passes B d h L := by
  refine carries_kills hm (natural_fixed hf _) hc ?_
  intro x hx hr
  refine cone_zero (a := a) (t := fun K => h K x) (by rw [← faces_at,ht,LinearMap.zero_apply]) ?_
  intro I hi hil
  refine he I hi hil x hx (rel_set ?_ hr)
  intro z hz
  rw [SetLike.mem_coe,fixes_all,List.forall_mem_cons]
  refine ⟨ha z hz,?_⟩
  obtain ⟨hd,_⟩ := hm
  exact fun v hv => (fixes_all _ _ _).mp (hd hz) v (hi.subset hv)

theorem ladder_next (ho : Ordered B) (ht : Ladder B f p (q+1) h)
    (he : ∀ L, Full B (p+1) L → Passes B (q+1) (faces h) L) :
    ∃ g, Ladder B f (p+1) q g := by
  obtain ⟨u,hu,hu'⟩ := integrate_many (natural_faces (ladder_natural ht)) he
  exact ⟨_,.next ht (mean_natural _ hu) (signed_mean _ _)
    (mean_integrates ho (signed_faces (ladder_signed ht)) hu')⟩

#print axioms passes_perm
#print axioms passes_move
#print axioms passes_central
#print axioms carries_self
#print axioms passes_exchange
#print axioms cone_zero
#print axioms passes_cone
#print axioms ladder_next

end WeightProof.Frame

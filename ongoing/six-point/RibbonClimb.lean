import RibbonLaw

/-!
Alternating between horizontal and vertical primitives gives a finite correction.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Ribbon

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}

open WeightProof.LinearBar WeightProof.Polar


variable {X : ℕ → Type} [∀ i, CommMonoid (X i)]

variable {Y : System X}

def Rises (Y : System X) (p d : ℕ) := ∀ x ∈ Row (X d) p, δ _ (Y.up d x) = 0 →
  ∃ y ∈ Row (X d) p, δ _ y = 0 ∧ Y.up d y = Y.up d (route (stretch _) p d x)

theorem lift_edge (H : MixedZero Y) (hp : 0 < p) (ih : Rises Y (p+1) d)
    {x : Maps (X (d+1))} (hx : x ∈ Row _ p) (hc : δ _ (Y.up _ x) = 0) :
    ∃ b ∈ Row _ p, Y.up d (δ _ b) = δ _ (route (stretch _) p (d+1) x) := by
  obtain ⟨a,ha,he⟩ := cover_row Y H hp hx hc
  obtain ⟨y,hy,hy',hk⟩ := ih a ha (by rw [he,delta_sq])
  obtain ⟨b,hb,hb'⟩ := hide y hy hy'
  refine ⟨b,hb,?_⟩
  rw [hb',← dodge_map (Y.up d) (Y.equiv d),hk,← route_map (Y.up d) (Y.equiv d),
    he,route,LinearMap.comp_apply,LinearMap.comp_apply,
    route_map (δ _) stretch_cob,dodge_map (δ _) stretch_cob]

theorem correct (H : MixedZero Y) (hp : 0 < p) (ih : Rises Y (p+1) d)
    {x : Maps (X (d+1))} (hx : x ∈ Row _ p) (hc : δ _ (Y.up _ x) = 0) :
    ∃ b ∈ Row _ p, δ _ (route (stretch _) p (d+1) x - Y.up d b) = 0 := by
  obtain ⟨b,hb,he⟩ := lift_edge H hp ih hx hc
  exact ⟨b,hb,by rw [map_sub,Y.commute,he,sub_self]⟩

theorem rises (H : MixedZero Y) (hp : 0 < p) (d : ℕ) : Rises Y p d := by
  induction d generalizing p with
  | zero =>
    intro x hx _
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Y.ground s x hx]
    exact ⟨0,(Row _ _).zero_mem,map_zero _,by rw [map_zero,map_zero,map_zero]⟩
  | succ d ih =>
    intro x hx hc
    obtain ⟨b,hb,he⟩ := correct H hp (ih (by omega)) hx hc
    refine ⟨_,(Row _ _).sub_mem (keep_route stretch_row hx _ _) (Y.preserve _ _ b hb),he,?_⟩
    rw [map_sub,Y.square,sub_zero]

theorem strictify (H : MixedZero Y) (hp : 0 < p)
    {x : Maps (X (d+1))} (hx : x ∈ Row _ p) (hc : δ _ (Y.up _ x) = 0) :
    ∃ b ∈ Row _ p, δ _ (route (stretch _) p (d+1) x - Y.up d b) = 0 :=
  correct H hp (rises H (by omega) d) hx hc

#print axioms lift_edge
#print axioms correct
#print axioms rises
#print axioms strictify

end WeightProof.Ribbon

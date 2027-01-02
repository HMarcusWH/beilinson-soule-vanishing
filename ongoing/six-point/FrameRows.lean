import FrameDesign

/-!
The two differentials commute. Antisymmetrizing a primitive only
requires a transposition, which is invertible over rational coefficients.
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

def atChain (x : Chain G) : Form G →+ ℚ where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Group G] in
theorem faces_at (h : Row G V) (x : Chain G) (L : List V) :
    faces h L x = faces (fun K => h K x) L := faces_map (atChain x) h L

theorem natural_faces (hh : Natural B h) : Natural B (faces h) := by
  intro a L x
  rw [faces_at,faces_at,move,faces_list]
  exact faces_congr fun K _ _ => hh a K x

theorem skew_faces (hh : Skew B p h) : Skew B (p+1) (faces h) := by
  intro L hL hp
  apply faces_flip (by rw [hL.2];exact hp)
  intro K hK hl h2
  have he : K.length = p := Nat.succ.inj (hl.trans hL.2)
  exact hh K ⟨B.sub hK hL.1,he⟩ (by omega)

theorem sub_full (hL : Full B (p+1) L) {K : List V} (hK : K.Sublist L)
    (hl : K.length+1 = L.length) : Full B p K :=
  ⟨B.sub hK hL.1,Nat.succ.inj (hl.trans hL.2)⟩

theorem faces_integrate (he : Integrates B p q h g) :
    Integrates B (p+1) q (faces h) (faces g) := by
  intro L hL x hx
  rw [faces_at,faces_at]
  exact faces_congr fun K hK hl => he _ (sub_full hL hK hl) x hx

theorem closed_faces (hh : Flat B p h) (he : Integrates B p (q+1) h g)
    (hL : Full B (p+1) L) : Closed q (faces g L) := by
  intro x hx
  rw [faces_integrate he _ hL x hx,hh _ hL]
  rfl

def skewPart (g : Row G V) (L : List V) : Form G :=
  (2:ℚ)⁻¹ • (g L - g (flip L))

theorem skew_part (B : Design G V) (p : ℕ) (g : Row G V) : Skew B p (skewPart g) := by
  intro L _ _
  rw [skewPart,skewPart,flip_invol,← smul_neg,neg_sub]

theorem natural_part (hh : Natural B g) : Natural B (skewPart g) := by
  intro a L x
  simp only [skewPart,move_flip,LinearMap.smul_apply,LinearMap.sub_apply]
  rw [hh a L x,hh a (flip L) x]

theorem integrate_part (hp : 2 ≤ p) (hh : Skew B p h) (he : Integrates B p q h g) :
    Integrates B p q h (skewPart g) := by
  intro L hL x hx
  rw [skewPart,LinearMap.smul_apply,LinearMap.sub_apply,he _ hL _ hx,
    he _ (flip_full _ hL) _ hx,hh _ hL hp,LinearMap.neg_apply,smul_eq_mul]
  ring

theorem natural_fixed (hh : Natural B h) (L : List V) : Fixed (fixers B L) (h L) := by
  intro a ha x
  have hf := hh a L x
  rwa [show move B a L = L from ha] at hf

theorem kills_of_swap (hn : Natural B h) (hs : Skew B p h) (hp : 2 ≤ p)
    (hL : Full B p L) (hc : Closed q (h L)) (ht : Swap B q L) :
    Kills (fixers B L) q (h L) := by
  obtain ⟨t,σ,he,ha,hf⟩ := ht
  apply kills_swap ha hf hc (natural_fixed hn _)
  intro x
  have hy := hn t L x
  rw [he,hs _ hL hp,LinearMap.neg_apply] at hy
  linarith

#print axioms faces_at
#print axioms natural_faces
#print axioms skew_faces
#print axioms sub_full
#print axioms faces_integrate
#print axioms closed_faces
#print axioms skew_part
#print axioms natural_part
#print axioms integrate_part
#print axioms natural_fixed
#print axioms kills_of_swap

end WeightProof.Frame

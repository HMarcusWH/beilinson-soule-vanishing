import RayFilling

/-!
Include only rank-two circuits whose every projective projection survives, with one common separating cocycle. Supply a separate exact alternative for the degree-four problem.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.RayCircuits

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

open WeightProof.Rays

def Obstructed (x : Cycle (SGroup F 2) d) : Prop :=
  (∃ t, Config (plane F) d t ∧ ∀ A, Point A → pairAtPoint A t x.val = 1) ∧
  ∀ A, Point A → projectList A x.val ∉ fillings F (d+1)

theorem obstructed [IsAlgClosed F] (hd : 4 ≤ d) {x : Cycle (SGroup F 2) d}
    (hx : detect 2 (SGroup F 2).subtype (cl d x) ≠ 0) : Obstructed x :=
  ⟨point_persists hd hx,fun _ ha he => hx (point_kills hd ha ((list_iff _ _).mp he))⟩

def Qualifies : ∀ {n}, Cycle (SGroup F n) d → Prop
  | 2,x => Obstructed x
  | _,_ => True

theorem qualifies [IsAlgClosed F] (hw : 2 ≤ w) (hd : 2*w ≤ d)
    {x : Cycle (SGroup F n) d} (hr : w ≤ n)
    (hx : detect w (SGroup F n).subtype (cl d x) ≠ 0) : Qualifies x := by
  by_cases hn : n = 2
  · subst n
    have hh : w = 2 := by omega
    subst w
    exact obstructed hd hx
  unfold Qualifies
  split
  · contradiction
  trivial

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n m, 2 ≤ w → 2*w ≤ d → n < d →
      ∀ x : Cycle (SGroup (AlgebraicClosure k) n) d, SingleCircuits.Residual w m x →
        PaintCircuits.Present w x → Qualifies x → (result w x).val ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [PaintCircuits.all_iff]
  refine ⟨fun h k _ hk w d n m hw hd hn x hx hp _ => h k hk w d n m hw hd hn x hx hp,?_⟩
  intro h k inst hk w d n m hw hd hn x hx hp
  by_contra ht
  have hr := hx.rank
  rw [result_iff (by omega) (by omega)] at ht
  exact ht ((result_iff (by omega) (by omega) w x).mp
    (h k hk w d n m hw hd hn x hx hp (qualifies hw hd hr ht)))

def Test (F : Type) [Field F] (d n : ℕ) :=
  ∀ m, ∀ x : Cycle (SGroup F n) d, SingleCircuits.Residual 2 m x →
    PaintCircuits.Present 2 x → Qualifies x → (result 2 x).val ∈ Boundary _ d

theorem four_iff (F : Type) [Field F] [IsAlgClosed F] :
    Vanishes F 2 4 ↔ Test F 4 2 ∧ Test F 4 3 := by
  constructor
  · intro h
    have he (n : ℕ) (hn : 2 ≤ n) : Test F 4 n := by
      intro _ x _ _ _
      rw [result_iff (by decide) hn]
      by_contra ht
      exact ((seen_iff (by decide)).mpr ⟨_,seen_rep ht⟩) h
    exact ⟨he 2 (by decide),he 3 (by decide)⟩
  rintro ⟨h2,h3⟩
  by_contra h
  obtain ⟨n,m,x,hx,ht⟩ := SingleCircuits.surviving (by decide) (by decide) (earlier_two _) h
  rw [SingleCircuits.output_iff (by decide)] at ht
  have hn := hx.rank
  have hl := first_lt (by decide) hx.first (seen_rep ht)
  have he : Test F 4 n := by
    rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl <;> assumption
  exact ht ((result_iff (by decide) hn 2 x).mp
    (he m x hx (PaintCircuits.present (by decide) (by decide) hx ht)
      (qualifies (by decide) (by decide) hn ht)))

theorem four_reduction [IsAlgClosed F] (hp : Projective F 4) (h3 : Test F 4 3) :
    Vanishes F 2 4 :=
  (four_iff F).mpr ⟨fun _ x _ _ _ => Rays.four hp x,h3⟩

#print axioms obstructed
#print axioms qualifies
#print axioms all_iff
#print axioms four_iff
#print axioms four_reduction

end WeightProof.RayCircuits

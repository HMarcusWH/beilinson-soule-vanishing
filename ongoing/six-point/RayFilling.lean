import RayLists

/-!
Exact projective boundary comparison and a sufficient condition for all rank-two outputs. The comparison uses all new rows of the filling.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.OneCycle WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 2} {k d : ℕ}

variable {A : Label F} {L : List (Label F)} {x : Cycle (SGroup F 2) d}

def Pairing (t : List (Label F) → ℚ) : Chains F →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ t

omit [Field F] in
theorem pairing_atom (t : List (Label F) → ℚ) (L : List (Label F)) :
    Pairing t (atom L) = t L := by
  rw [Pairing,atom,Finsupp.linearCombination_single,one_smul]

theorem list_iff [IsAlgClosed F] (A : Label F) (x : Cycle (SGroup F 2) d) :
    projectList A x.val ∈ fillings F (d+1) ↔ Clear A x := by
  constructor
  · intro hm t ht
    have hh : fillings F (d+1) ≤ LinearMap.ker (Pairing t) := by
      rw [atom_fill]
      simpa only [pairing_atom] using ht
    have he := LinearMap.mem_ker.mp (hh hm)
    rw [project_apply] at he
    simpa only [pairing_atom] using he
  intro hc
  by_contra hn
  obtain ⟨ℓ,hh,he⟩ := Submodule.exists_le_ker_of_notMem hn
  exact hh ((project_apply _ _ _).trans (hc _ ((atom_fill _ _).mp he)))

theorem project_exact [IsAlgClosed F] (hd : 2 ≤ d) (ha : Point A) (x : Cycle (SGroup F 2) d) :
    projectList A x.val ∈ fillings F (d+1) ↔
      cl d x ∈ LinearMap.range (fwd d (upper F).subtype) :=
  (list_iff A x).trans (point_exact hd ha x)

theorem project_fills [IsAlgClosed F] (hd : 4 ≤ d) (ha : Point A)
    (hx : projectList A x.val ∈ fillings F (d+1)) :
    (Newton.result 2 x).val ∈ Boundary _ d :=
  point_fills hd ha ((list_iff _ _).mp hx)

theorem trail_points (ha : Point A) (s : Slat (SGroup F 2)) {L : List (Label F)}
    (hl : ∀ C ∈ L, Point C) : ∀ C ∈ trail (plane F) A s L, Point C := by
  induction s generalizing L with
  | tip u =>
    intro C hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact turn_point u.val ha
    exact hl C hc
  | add u s ih =>
    rw [trail]
    apply ih
    intro C hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact turn_point u.val ha
    exact hl C hc

def PointChain (k : ℕ) (z : Chains F) := ∀ L ∈ z.support, Full (repeated F) k L

theorem project_degree (ha : Point A) (x : Cycle (SGroup F 2) d) :
    PointChain (d+1) (projectList A x.val) := by
  intro L hL
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hL)
  have he : s.len = d := (Finsupp.mem_supported _ _).mp (graded_le x.property.1) hs
  exact ⟨trail_points ha s (by simp),by rw [trail_length,he];rfl⟩

def Projective (F : Type) [Field F] (d : ℕ) :=
  ∀ z : Chains F, PointChain (d+1) z → side F z ∈ zeroLists F d → z ∈ fillings F (d+1)

theorem plane_suffices [IsAlgClosed F] (hd : 4 ≤ d) (hp : Projective F d)
    (x : Cycle (SGroup F 2) d) : (Newton.result 2 x).val ∈ Boundary _ d := by
  have ha := pole_point F 1
  exact project_fills hd ha (hp _ (project_degree ha x) (project_closed (by omega) x ha))

theorem four [IsAlgClosed F] (hp : Projective F 4) (x : Cycle (SGroup F 2) 4) :
    (Newton.result 2 x).val ∈ Boundary _ 4 := plane_suffices (by decide) hp x

#print axioms pairing_atom
#print axioms list_iff
#print axioms project_exact
#print axioms project_fills
#print axioms trail_points
#print axioms project_degree
#print axioms plane_suffices
#print axioms four

end WeightProof.Rays

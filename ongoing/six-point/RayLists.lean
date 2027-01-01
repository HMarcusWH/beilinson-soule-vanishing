import RayProjective

/-!
An explicit rational presentation by ordered lists. Generators of null relations are adjacent exchanges, changes of basis and alternating deletions.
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

abbrev Chains (F : Type) := List (Label F) →₀ ℚ

def atom (L : List (Label F)) : Chains F := Finsupp.single L 1

def side (F : Type) [Field F] : Chains F →ₗ[ℚ] Chains F :=
  Finsupp.linearCombination ℚ (faces atom)

theorem side_atom (F : Type) [Field F] (L : List (Label F)) :
    side F (atom L) = faces atom L := by
  rw [side,atom,Finsupp.linearCombination_single,one_smul]

def projectList (A : Label F) (z : Chain (SGroup F 2)) : Chains F :=
  z.mapDomain (fun s => trail (plane F) A s [])

theorem project_size (A : Label F) (z : Chain (SGroup F 2)) :
    (projectList A z).support.card ≤ z.support.card := map_bound _ _

inductive ZeroList (F : Type) [Field F] (p : ℕ) : Chains F → Prop
  | swap (I : List (Label F)) (a b : Label F) (J : List (Label F)) :
    ZeroList F p (atom (I ++ b::a::J) + atom (I ++ a::b::J))
  | change (K : List (Label F)) (h : Full (plane F) p K) (g : Single F 2) :
    ZeroList F p (atom (K.map (turn g)) - atom K)

def zeroLists (F : Type) [Field F] (p : ℕ) : Submodule ℚ (Chains F) :=
  Submodule.span ℚ {z | ZeroList F p z}

def fillings (F : Type) [Field F] (p : ℕ) : Submodule ℚ (Chains F) :=
  zeroLists F p ⊔ Submodule.span ℚ {z | ∃ L, Full (plane F) (p+1) L ∧ faces atom L = z}

theorem atom_zero (ℓ : Chains F →ₗ[ℚ] ℚ) (p : ℕ) :
    zeroLists F p ≤ LinearMap.ker ℓ ↔
      Signed (fun L => ℓ (atom L)) ∧ Invariant F p (fun L => ℓ (atom L)) := by
  rw [zeroLists,Submodule.span_le]
  constructor
  · intro h
    constructor
    · intro I a b J
      have hh := LinearMap.mem_ker.mp (h (ZeroList.swap I a b J))
      rwa [map_add,add_eq_zero_iff_eq_neg] at hh
    intro K hk g
    have hh := LinearMap.mem_ker.mp (h (ZeroList.change K hk g))
    rwa [map_sub,sub_eq_zero] at hh
  rintro ⟨hs,hi⟩ z hz
  change ℓ z = 0
  change ZeroList F p z at hz
  cases hz with
  | swap I a b J => rw [map_add,add_eq_zero_iff_eq_neg];exact hs I a b J
  | change K hk g => rw [map_sub,sub_eq_zero];exact hi K hk g

theorem atom_fill [IsAlgClosed F] (ℓ : Chains F →ₗ[ℚ] ℚ) (d : ℕ) :
    fillings F (d+1) ≤ LinearMap.ker ℓ ↔ Config (plane F) d (fun L => ℓ (atom L)) := by
  rw [fillings,sup_le_iff,atom_zero,Submodule.span_le]
  constructor
  · rintro ⟨⟨hs,hi⟩,he⟩
    refine ⟨hs,fun K hk u => hi _ hk u.val,fun K hk => ?_⟩
    exact (faces_map ℓ.toAddMonoidHom atom K).symm.trans (LinearMap.mem_ker.mp (he ⟨K,hk,rfl⟩))
  intro h
  refine ⟨⟨h.sign,projective_inv h⟩,?_⟩
  rintro _ ⟨K,hk,rfl⟩
  change ℓ (faces atom K) = 0
  exact (faces_map ℓ.toAddMonoidHom atom K).trans (h.closed K hk)

theorem project_apply (A : Label F) (z : Chain (SGroup F 2)) (ℓ : Chains F →ₗ[ℚ] ℚ) :
    ℓ (projectList A z) = pairAtPoint A (fun L => ℓ (atom L)) z := by
  rw [projectList,Finsupp.mapDomain,pairAtPoint,Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_mul,← map_smul,atom,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem project_closed (hd : 0 < d) (x : Cycle (SGroup F 2) d) (ha : Point A) :
    side F (projectList A x.val) ∈ zeroLists F d := by
  by_contra hn
  obtain ⟨ℓ,hh,he⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨hs,hi⟩ := (atom_zero _ _).mp he
  apply hh
  have hp := project_apply A x.val (ℓ.comp (side F))
  have hg (K : List (Label F)) : (ℓ.comp (side F)) (atom K) = faces (fun L => ℓ (atom L)) K := by
    rw [LinearMap.comp_apply,side_atom]
    exact faces_map ℓ.toAddMonoidHom _ _
  simp only [hg,LinearMap.comp_apply] at hp
  exact hp.trans (point_closed hd x ha hs hi)

#print axioms side_atom
#print axioms project_size
#print axioms atom_zero
#print axioms atom_fill
#print axioms project_apply
#print axioms project_closed

end WeightProof.Rays

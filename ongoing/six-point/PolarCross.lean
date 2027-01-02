import GridGenerate
import PolarSpace

/-! Multiplying two homology classes in a common stage of the pair system. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

open Grid

variable {V : Type} [AddCommGroup V] [Module ℚ V] {l : ℕ}

def Compatible (B : ∀ n, Level F p n →ₗ[ℚ] Level F q n →ₗ[ℚ] V) :=
  ∀ n m (u : n ≤ m) x y,
    B m (fwd p (SquareGL.pad F u) x) (fwd q (SquareGL.pad F u) y) = B n x y

variable {B : ∀ n, Level F p n →ₗ[ℚ] Level F q n →ₗ[ℚ] V}

def atMax (B : ∀ n, Level F p n →ₗ[ℚ] Level F q n →ₗ[ℚ] V) (x : Level F p n) (m : ℕ) :
    Level F q m →ₗ[ℚ] V :=
  (B (max n m) (fwd p (SquareGL.pad F (le_max_left n m)) x)).comp
    (fwd q (SquareGL.pad F (le_max_right n m)))

theorem atMax_eq (h : Compatible B) (x : Level F p n) (y : Level F q m)
    (u : n ≤ l) (v : m ≤ l) :
    atMax B x m y = B l (fwd p (SquareGL.pad F u) x) (fwd q (SquareGL.pad F v) y) := by
  rw [atMax,LinearMap.comp_apply,← h _ _ (max_le u v),fwd_fwd,fwd_fwd,
    SquareGL.pad_comp_pad,SquareGL.pad_comp_pad]

theorem atMax_pad (h : Compatible B) (x : Level F p n) (m l : ℕ) (u : m ≤ l) (y : Level F q m) :
    atMax B x l (fwd q (SquareGL.pad F u) y) = atMax B x m y := by
  rw [atMax_eq h x y (le_max_left n l) (u.trans (le_max_right n l)),
    atMax,LinearMap.comp_apply,fwd_fwd,SquareGL.pad_comp_pad]

def secondLift (h : Compatible B) (n : ℕ) : Level F p n →ₗ[ℚ] Space F q →ₗ[ℚ] V where
  toFun x := liftFull (atMax B x) (atMax_pad h x)
  map_add' x y := by
    refine LinearMap.ext fun t => ?_
    obtain ⟨m,z,rfl⟩ := full_cover t
    simp only [LinearMap.add_apply,liftFull_apply,atMax,LinearMap.comp_apply,map_add]
  map_smul' c x := by
    refine LinearMap.ext fun t => ?_
    obtain ⟨m,z,rfl⟩ := full_cover t
    simp only [RingHom.id_apply,LinearMap.smul_apply,liftFull_apply,atMax,
      LinearMap.comp_apply,map_smul]

theorem second_apply (h : Compatible B) (x : Level F p n) (y : Level F q m) :
    secondLift h n x (put m y) = atMax B x m y := liftFull_apply (atMax B x) (atMax_pad h x) y

theorem second_pad (h : Compatible B) (n m : ℕ) (u : n ≤ m) (x : Level F p n) :
    secondLift h m (fwd p (SquareGL.pad F u) x) = secondLift h n x := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨l,y,rfl⟩ := full_cover t
  rw [second_apply,second_apply,atMax_eq h x y (u.trans (le_max_left m l)) (le_max_right m l),
    atMax,LinearMap.comp_apply,fwd_fwd,SquareGL.pad_comp_pad]

def extendBoth (h : Compatible B) : Space F p →ₗ[ℚ] Space F q →ₗ[ℚ] V :=
  liftFull (secondLift h) (second_pad h)

theorem extend_both (h : Compatible B) (x : Level F p n) (y : Level F q n) :
    extendBoth h (put n x) (put n y) = B n x y := by
  rw [extendBoth,liftFull_apply,second_apply,atMax_eq h x y le_rfl le_rfl,
    SquareGL.pad_refl,fwd_id,fwd_id]

def pairProduct (F : Type) [Field F] (e : p+q=d) (n : ℕ) :
    Level F p n →ₗ[ℚ] Level F q n →ₗ[ℚ] Pairs F d :=
  (LinearMap.llcomp ℚ _ _ _ (pairAt n)).comp (cross e)

theorem pairProduct_pad (F : Type) [Field F] (e : p+q=d) : Compatible (pairProduct F e) := by
  intro n m u x y
  change pairAt m (cross e (fwd p (SquareGL.pad F u) x) (fwd q (SquareGL.pad F u) y)) =
    pairAt n (cross e x y)
  rw [← cross_fwd]
  exact pair_pad u _

def both (F : Type) [Field F] (e : p+q=d) : Space F p →ₗ[ℚ] Space F q →ₗ[ℚ] Pairs F d :=
  extendBoth (pairProduct_pad F e)

theorem both_apply (e : p+q=d) (x : Level F p n) (y : Level F q n) :
    both F e (put n x) (put n y) = pairAt n (cross e x y) :=
  extend_both (pairProduct_pad F e) x y

theorem common (x : Space F p) (y : Space F q) :
    ∃ (n : ℕ) (a : Level F p n) (b : Level F q n), put n a = x ∧ put n b = y := by
  obtain ⟨r,a,rfl⟩ := full_cover x
  obtain ⟨s,b,rfl⟩ := full_cover y
  exact ⟨max r s,_,_,full_pad (le_max_left ..) a,full_pad (le_max_right ..) b⟩

#print axioms atMax_eq
#print axioms atMax_pad
#print axioms second_apply
#print axioms second_pad
#print axioms extend_both
#print axioms pairProduct_pad
#print axioms both_apply
#print axioms common

end WeightProof.Polar

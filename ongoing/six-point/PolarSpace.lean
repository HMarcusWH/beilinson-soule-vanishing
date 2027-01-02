import Tensor

/-!
Stable group homology before taking primitives, and a second
direct limit for pairs of factors. The direct-limit interface
follows RegImage.Stable.Stable.
-/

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

abbrev Single (F : Type) [Field F] (n : ℕ) := SquareGL F n
abbrev Duo (F : Type) [Field F] (n : ℕ) := Single F n × Single F n

abbrev Level (F : Type) [Field F] (d n : ℕ) := Hom (Single F n) d

def system (F : Type) [Field F] (d n m : ℕ) (h : n ≤ m) : Level F d n →ₗ[ℚ] Level F d m := fwd d (SquareGL.pad F h)

def Space (F : Type) [Field F] (d : ℕ) : Type :=
  Module.DirectLimit (Level F d) (system F d)

instance : AddCommGroup (Space F d) :=
  @Module.DirectLimit.addCommGroup ℚ _ ℕ _ _ (Level F d)
    (fun n => inferInstanceAs (AddCommGroup (Level F d n))) _ (system F d)

instance : Module ℚ (Space F d) := Module.DirectLimit.module (Level F d) (system F d)

instance : DirectedSystem (Level F d) (fun i j h => system F d i j h) where
  map_self _ x := by rw [system,SquareGL.pad_refl,fwd_id]
  map_map _ _ _ _ _ x := by simp only [system,fwd_fwd,SquareGL.pad_comp_pad]

def put (n : ℕ) : Level F d n →ₗ[ℚ] Space F d :=
  Module.DirectLimit.of ℚ ℕ (Level F d) (system F d) n

theorem full_pad (h : n ≤ m) (x : Level F d n) :
    put m (fwd d (SquareGL.pad F h) x) = put n x :=
  Module.DirectLimit.of_f (f := system F d) (hij := h) (x := x)

theorem full_ker (x : Level F d n) :
    put n x = 0 ↔ ∃ (m : ℕ) (h : n ≤ m), fwd d (SquareGL.pad F h) x = 0 := by
  refine ⟨fun h => Module.DirectLimit.of.zero_exact h, ?_⟩
  rintro ⟨m,h,e⟩
  rw [← full_pad h,e,map_zero]

theorem full_cover (z : Space F d) :
    ∃ (n : ℕ) (x : Level F d n), put n x = z := Module.DirectLimit.exists_of z

def liftFull {V : Type} [AddCommGroup V] [Module ℚ V]
    (g : ∀ n, Level F d n →ₗ[ℚ] V)
    (h : ∀ n m (u : n ≤ m) x, g m (fwd d (SquareGL.pad F u) x) = g n x) :
    Space F d →ₗ[ℚ] V :=
  Module.DirectLimit.lift ℚ ℕ (Level F d) (system F d) g h

theorem liftFull_apply {V : Type} [AddCommGroup V] [Module ℚ V]
    (g : ∀ n, Level F d n →ₗ[ℚ] V)
    (h : ∀ n m (u : n ≤ m) x, g m (fwd d (SquareGL.pad F u) x) = g n x)
    (x : Level F d n) : liftFull g h (put n x) = g n x := Module.DirectLimit.lift_of g h x

def padPair (F : Type) [Field F] (u : n ≤ m) : Duo F n →* Duo F m :=
  (SquareGL.pad F u).prodMap (SquareGL.pad F u)

theorem padPair_id : padPair F (le_rfl : n ≤ n) = MonoidHom.id _ := by
  rw [padPair,SquareGL.pad_refl]
  exact MonoidHom.ext fun _ => rfl

theorem padPair_comp (u : n ≤ m) (v : m ≤ r) :
    (padPair F v).comp (padPair F u) = padPair F (u.trans v) := by
  change ((SquareGL.pad F v).comp (SquareGL.pad F u)).prodMap
    ((SquareGL.pad F v).comp (SquareGL.pad F u)) = _
  rw [SquareGL.pad_comp_pad]
  rfl

abbrev PairStage (F : Type) [Field F] (d n : ℕ) := Hom (Duo F n) d

def pairSystem (F : Type) [Field F] (d n m : ℕ) (h : n ≤ m) : PairStage F d n →ₗ[ℚ] PairStage F d m := fwd d (padPair F h)

def Pairs (F : Type) [Field F] (d : ℕ) : Type :=
  Module.DirectLimit (PairStage F d) (pairSystem F d)

instance : AddCommGroup (Pairs F d) :=
  @Module.DirectLimit.addCommGroup ℚ _ ℕ _ _ (PairStage F d)
    (fun n => inferInstanceAs (AddCommGroup (PairStage F d n))) _ (pairSystem F d)

instance : Module ℚ (Pairs F d) := Module.DirectLimit.module (PairStage F d) (pairSystem F d)

instance : DirectedSystem (PairStage F d) (fun i j h => pairSystem F d i j h) where
  map_self _ x := by rw [pairSystem,padPair_id,fwd_id]
  map_map _ _ _ _ _ x := by simp only [pairSystem,fwd_fwd,padPair_comp]

def pairAt (n : ℕ) : PairStage F d n →ₗ[ℚ] Pairs F d :=
  Module.DirectLimit.of ℚ ℕ (PairStage F d) (pairSystem F d) n

theorem pair_pad (h : n ≤ m) (x : PairStage F d n) :
    pairAt m (fwd d (padPair F h) x) = pairAt n x :=
  Module.DirectLimit.of_f (f := pairSystem F d) (hij := h) (x := x)

theorem pair_ker (x : PairStage F d n) :
    pairAt n x = 0 ↔ ∃ (m : ℕ) (h : n ≤ m), fwd d (padPair F h) x = 0 := by
  refine ⟨fun h => Module.DirectLimit.of.zero_exact h, ?_⟩
  rintro ⟨m,h,e⟩
  rw [← pair_pad h,e,map_zero]

theorem pair_cover (z : Pairs F d) :
    ∃ (n : ℕ) (x : PairStage F d n), pairAt n x = z := Module.DirectLimit.exists_of z

def liftPair {V : Type} [AddCommGroup V] [Module ℚ V]
    (g : ∀ n, PairStage F d n →ₗ[ℚ] V)
    (h : ∀ n m (u : n ≤ m) x, g m (fwd d (padPair F u) x) = g n x) :
    Pairs F d →ₗ[ℚ] V :=
  Module.DirectLimit.lift ℚ ℕ (PairStage F d) (pairSystem F d) g h

theorem liftPair_apply {V : Type} [AddCommGroup V] [Module ℚ V]
    (g : ∀ n, PairStage F d n →ₗ[ℚ] V)
    (h : ∀ n m (u : n ≤ m) x, g m (fwd d (padPair F u) x) = g n x)
    (x : PairStage F d n) : liftPair g h (pairAt n x) = g n x := Module.DirectLimit.lift_of g h x

def includePrim (F : Type) [Field F] (d : ℕ) : K F d →ₗ[ℚ] Space F d :=
  Module.DirectLimit.lift ℚ ℕ (Stage F d) (Stable.system F d)
    (fun n => (put n).comp (Prim _ _).subtype) (fun _ _ h x => full_pad h x.val)

theorem prim_apply (x : Stage F d n) : includePrim F d (ι n x) = put n x.val :=
  Module.DirectLimit.lift_of _ _ _

theorem prim_injective : Function.Injective (includePrim F d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,_,x,rfl⟩ := Stable.cover 0 z
  rw [prim_apply,full_ker] at hz
  obtain ⟨m,h,e⟩ := hz
  exact (Stable.ker x).mpr ⟨m,h,Subtype.ext e⟩

#print axioms full_pad
#print axioms full_ker
#print axioms full_cover
#print axioms liftFull_apply
#print axioms padPair_id
#print axioms padPair_comp
#print axioms pair_pad
#print axioms pair_ker
#print axioms pair_cover
#print axioms liftPair_apply
#print axioms prim_apply
#print axioms prim_injective

end WeightProof.Polar

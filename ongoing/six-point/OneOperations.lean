import OneFilter

/-!
The Adams and doubling stages on ordinary cycles. The first is
interpreted through the primitive projection, the second on full homology.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.OneCycle

open WeightProof.Polar WeightProof.Cone

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


def stable (F : Type) [Field F] (d n : ℕ) : Bar F d n →ₗ[ℚ] Space F d :=
  (put n).comp (cl d)

def projected (F : Type) [Field F] (d n : ℕ) : Bar F d n →ₗ[ℚ] K F d :=
  (project F d).comp (stable F d n)

theorem stable_pad (u : n ≤ m) (x : Bar F d n) :
    stable F d m (pad u x) = stable F d n x := full_pad u (cl d x)

theorem projected_pad (u : n ≤ m) (x : Bar F d n) :
    projected F d m (pad u x) = projected F d n x := by
  rw [projected,projected,LinearMap.comp_apply,LinearMap.comp_apply,stable_pad]

theorem projected_push (f : Single F n →* Single F m) (x : Bar F d n) :
    projected F d m (pushCycle d f x) = symbol f (cl d x) := rfl

theorem projected_id (x : Bar F d n) :
    projected F d n x = symbol (MonoidHom.id _) (cl d x) := by
  rw [symbol_apply,fwd_id]
  rfl

def doubling (F : Type) [Field F] (d : ℕ) : Step F d where
  next r := r+r
  up r := Nat.le_add_right r r
  apply r := pushCycle d (twice F r)
  cost := 1
  bound r x := by rw [one_mul];exact size_push _ x

theorem doubling_agrees (F : Type) [Field F] (d : ℕ) :
    Agrees (doubling F d) (stable F d) (double F d) :=
  ⟨fun _ _ => stable_pad,fun _ x => (double_apply (cl d x)).symm⟩

theorem wedge_smaller (n : ℕ) : wedgeRank n ≤ n*n := by
  have hh := Fintype.card_le_of_injective (fun i : WedgeIndex n => i.val) Subtype.val_injective
  rw [← Fintype.card_fin (wedgeRank n),
    ← Fintype.card_congr (wedgeEquiv n)]
  simpa only [Fintype.card_prod,Fintype.card_fin] using hh

def adamsStep (F : Type) [Field F] (d : ℕ) : Step F d where
  next r := r*r
  up r := by nlinarith
  apply r := pushCycle d ((tensor r).gl F) -
    (2:ℚ) • ((pad (wedge_smaller r)).comp (pushCycle d ((wedge r).gl F)))
  cost := 2
  bound r x := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,two_mul]
    exact (size_sub _ _).trans (Nat.add_le_add (size_push _ x)
      ((size_smul _ _).trans ((size_push _ _).trans (size_push _ x))))

theorem adams_agrees (F : Type) [Field F] (hd : 0 < d) :
    Agrees (adamsStep F d) (projected F d) (Integral.psi F d) := by
  refine ⟨fun _ _ => projected_pad,?_⟩
  intro n x
  change projected F d (n*n) (pushCycle d ((tensor n).gl F) x -
    (2:ℚ) • pad (wedge_smaller n) (pushCycle d ((wedge n).gl F) x)) =
    Integral.psi F d (project F d (put n (cl d x)))
  rw [map_sub,map_smul,projected_pad,projected_push,projected_push,
    ← squareSymbols_project hd,squareSymbols_apply]
  rfl

#print axioms stable_pad
#print axioms projected_pad
#print axioms projected_push
#print axioms projected_id
#print axioms doubling_agrees
#print axioms wedge_smaller
#print axioms adams_agrees

end WeightProof.OneCycle

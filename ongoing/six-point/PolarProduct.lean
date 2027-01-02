import PolarExternal

/-!
The stable pairing of positive degrees factors through the two primitive
projectors. This constructs a product directly in the homology model.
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


open Grid

theorem raw_compatible (F : Type) [Field F] (e : p+q=d) (hp : 0 < p) (hq : 0 < q) :
    Compatible (fun n => rawProduct F e n n) := by
  intro n m u x y
  rw [raw_pad_left e hp,raw_pad_right e hq]

def pairing (F : Type) [Field F] (e : p+q=d) (hp : 0 < p) (hq : 0 < q) :
    Space F p →ₗ[ℚ] Space F q →ₗ[ℚ] K F d :=
  extendBoth (raw_compatible F e hp hq)

theorem pairing_apply (e : p+q=d) (hp : 0 < p) (hq : 0 < q) (x : Level F p n) (y : Level F q m) :
    pairing F e hp hq (put n x) (put m y) = rawProduct F e n m x y := by
  rw [pairing,extendBoth,liftFull_apply,second_apply,atMax,LinearMap.comp_apply,
    raw_pad_left e hp,raw_pad_right e hq]

theorem pairing_double_left (e : p+q=d) (hp : 0 < p) (hq : 0 < q) (x : Space F p) (y : Space F q) :
    pairing F e hp hq (double F p x) y = (2 : ℚ) • pairing F e hp hq x y := by
  obtain ⟨n,x,rfl⟩ := full_cover x
  obtain ⟨m,y,rfl⟩ := full_cover y
  have hh := raw_left_join e (by omega) (MonoidHom.id _) (MonoidHom.id _) x y
  rw [fwd_id] at hh
  rw [double_apply,pairing_apply,pairing_apply,two_smul]
  exact hh

theorem pairing_double_right (e : p+q=d) (hp : 0 < p) (hq : 0 < q) (x : Space F p) (y : Space F q) :
    pairing F e hp hq x (double F q y) = (2 : ℚ) • pairing F e hp hq x y := by
  obtain ⟨n,x,rfl⟩ := full_cover x
  obtain ⟨m,y,rfl⟩ := full_cover y
  have hh := raw_right_join e (by omega) (MonoidHom.id _) (MonoidHom.id _) x y
  rw [fwd_id] at hh
  rw [double_apply,pairing_apply,pairing_apply,two_smul]
  exact hh

theorem first_invariant {V : Type} [AddCommGroup V] [Module ℚ V] (f : Space F d →ₗ[ℚ] V)
    (h : ∀ x, f (double F d x) = (2 : ℚ) • f x) (x : Space F d) : f (first F d x) = f x := by
  let S : V →ₗ[ℚ] V := (2 : ℚ) • LinearMap.id
  have he (y : Space F d) : S (f y) = f (double F d y) := (h y).symm
  rw [first,← isolate_map _ he]
  exact isolate_fixed (by rw [pow_one];rfl) _

def product (F : Type) [Field F] (e : p+q=d) (hp : 0 < p) (hq : 0 < q) :
    K F p →ₗ[ℚ] K F q →ₗ[ℚ] K F d :=
  (LinearMap.lcomp ℚ (K F d) (includePrim F q)).comp ((pairing F e hp hq).comp (includePrim F p))

theorem product_project (e : p+q=d) (hp : 0 < p) (hq : 0 < q) (x : Space F p) (y : Space F q) :
    product F e hp hq (project F p x) (project F q y) = pairing F e hp hq x y := by
  change pairing F e hp hq (includePrim F p (project F p x)) (includePrim F q (project F q y)) = _
  rw [project_spec hp,project_spec hq,first_invariant _ (pairing_double_right e hp hq _)]
  exact first_invariant ((pairing F e hp hq).flip y) (fun u => pairing_double_left e hp hq u y) x

theorem product_symbol (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
    (f : G →* Single F n) (g : H →* Single F m) (x : Hom G p) (y : Hom H q) :
    product F e hp hq (symbol f x) (symbol g y) = bil (cross e x y)
      (f.comp (MonoidHom.fst G H)) (g.comp (MonoidHom.snd G H)) := by
  rw [symbol_apply,symbol_apply,product_project,pairing_apply,raw_natural]

#print axioms raw_compatible
#print axioms pairing_apply
#print axioms pairing_double_left
#print axioms pairing_double_right
#print axioms first_invariant
#print axioms product_project
#print axioms product_symbol

end WeightProof.Polar

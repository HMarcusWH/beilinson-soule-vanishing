module

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import WeightProof.Change

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Transfer

/-!
Rational restriction of scalars. At the single rank which witnesses
stable nullity, take a finite-dimensional representation of the larger
ring. The composite restricted to the base ring is conjugate to a
block sum with one copy per basis vector. This needs no compatibility
of transfer choices between ranks.
-/

open Stable Change Integral

variable {R S : Type} [CommRing R] [CommRing S] {d n k : ℕ}
    {G : Type} [Group G]

theorem trivial (x : Prim G d) :
    value (1 : G →* SquareGL R n) x = 0 := by
  let p : G × G →* SquareGL R n := 1
  have e : pfwd d (1 : G →* SquareGL R n) x =
      pfwd d (1 : G →* SquareGL R n) x + pfwd d (1 : G →* SquareGL R n) x :=
    pfwd_pair p x
  have h := add_left_cancel ((add_zero _).trans e)
  rw [value, ← h, map_zero]

theorem trivial_up (R : Type) [CommRing R] (G : Type) [Group G] (k : ℕ) :
    up (1 : G →* SquareGL R k) = 1 :=
  MonoidHom.ext fun _ => map_one (SquareGL.pad R (Nat.le_succ k))

theorem copies (f : G →* SquareGL R n) (x : Prim G d) (k : ℕ) :
    value (tens f (1 : G →* SquareGL R k)) x = (k:ℚ) • value f x := by
  induction k with
  | zero =>
    have e : tens f (1 : G →* SquareGL R 0) = 1 := by
      apply MonoidHom.ext
      intro a
      apply Units.ext
      ext i
      have := i.isLt
      exact False.elim (Nat.not_lt_zero i.val (this.trans_eq (Nat.mul_zero n)))
    rw [e,trivial,Nat.cast_zero,zero_smul]
  | succ k ih =>
    rw [← trivial_up R G k,value_tens_swap,value_tens_up,
      value_tens_swap (1 : G →* SquareGL R k) f,ih,Nat.cast_succ,add_smul,one_smul]

variable [Algebra R S]

def restrict (u : S →ₐ[R] Mat R k) (n : ℕ) :
    SquareGL S n →* SquareGL R (n*k) :=
  Units.map (((Matrix.reindexRingEquiv R finProdFinEquiv).toRingHom.comp
    ((Matrix.compRingEquiv (Fin n) (Fin k) R).toRingHom.comp
      u.toRingHom.mapMatrix)).toMonoidHom)

theorem restrict_entry (u : S →ₐ[R] Mat R k) (g : SquareGL S n)
    (i j : Fin n × Fin k) :
    (restrict u n g).val (finProdFinEquiv i) (finProdFinEquiv j) =
    u (g.val i.1 j.1) i.2 j.2 := by
  change ((Matrix.comp (Fin n) (Fin n) (Fin k) (Fin k) R (g.val.map u))
    (finProdFinEquiv.symm (finProdFinEquiv i)) (finProdFinEquiv.symm (finProdFinEquiv j))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem restrict_base (u : S →ₐ[R] Mat R k) (n : ℕ) :
    (restrict u n).comp (SquareGL.map (algebraMap R S) n) =
    tens (MonoidHom.id (SquareGL R n))
      (1 : SquareGL R n →* SquareGL R k) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  ext i j
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
  rw [MonoidHom.comp_apply,restrict_entry,tens_entry,SquareGL.map_val,Matrix.map_apply,
    AlgHom.commutes]
  change algebraMap R (Mat R k) _ i.2 j.2 = g.val i.1 j.1 * (1 : Mat R k) i.2 j.2
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

theorem faithful (u : S →ₐ[R] Mat R k) (hk : 0 < k) (d : ℕ) :
    Function.Injective (stable (algebraMap R S) d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,_,y,rfl⟩ := cover 0 x
  rw [on_ι, ker] at hx
  obtain ⟨m,h,he⟩ := hx
  rw [pfwd_pfwd, ← padding, ← pfwd_pfwd] at he
  let z := pfwd d (SquareGL.pad R h) y
  have eq : value ((restrict u m).comp (SquareGL.map (algebraMap R S) m)) z = 0 := by
    rw [value, ← pfwd_pfwd]
    change pfwd d (SquareGL.map (algebraMap R S) m) z = 0 at he
    rw [he,map_zero,map_zero]
  rw [restrict_base,copies,value_id,show ι m z = ι n y from compat h y] at eq
  have hne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [← inv_smul_smul₀ hne (ι n y),eq,smul_zero]

end WeightProof.Transfer

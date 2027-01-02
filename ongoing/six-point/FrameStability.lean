import FrameExchange

/-!
Rational bar homology over an infinite field is generated in rank d.
No stability theorem is imported as an assumption.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}

open Grid WeightProof.Integral

abbrev Last (F : Type) [Field F] (n : ℕ) :=
  fixers (vectors F (n+1)) (axes F [Fin.last n])

theorem last_entry (a : Last F n) (i : Fin 1) (j : Fin (n+1)) :
    a.val.val (i.natAdd n) j = (1 : Mat F (n+1)) (i.natAdd n) j := by
  have he : i.natAdd n = Fin.last n := Fin.ext (by simp)
  rw [he]
  exact (fixed_rows _ [Fin.last n]).mp a.property _ (by simp) _

theorem last_preserves (F : Type) [Field F] (n : ℕ) :
    Preserves (Last F n).subtype := by
  intro a i j
  change a.val.val _ _ = _
  rw [last_entry,one_apply,ite_eq_right]
  exact fun h => (by have := congrArg Fin.val h; simp at this;omega)

def forget (F : Type) [Field F] (n : ℕ) : Last F n →* Single F n :=
  (leftBlock (last_preserves F n)).toHomUnits

theorem last_trivial (F : Type) [Field F] (n : ℕ) :
    (rightBlock (last_preserves F n)).toHomUnits = 1 := by
  refine MonoidHom.ext fun a => Units.ext ?_
  ext i j
  change a.val.val (i.natAdd n) (j.natAdd n) = (1 : Mat F 1) i j
  rw [last_entry]
  simp [one_apply]

theorem last_fwd (F : Type) [Field F] (n d : ℕ) :
    fwd d (Last F n).subtype =
      fwd d ((SquareGL.pad F (Nat.le_succ n)).comp (forget F n)) := by
  rw [block_fwd (last_preserves F n),last_trivial]
  exact congrArg (fwd d) (MonoidHom.ext fun a => (SquareGL.pad_add (forget F n a) 1).symm)

theorem pad_surj [Infinite F] (hd : 0 < d) (hn : d ≤ n) :
    Function.Surjective (fwd d (SquareGL.pad F (Nat.le_succ n))) := by
  let f := SquareGL.pad F (Nat.le_succ n)
  let W := LinearMap.range (fwd d f)
  have hc : Cycle _ d ≤ chainSpace W := by
    refine last_spans hd hn (chain_boundary W) ?_
    intro z hz
    rw [chain_iff (push_cycle _ hz)]
    let y : Cycle (Last F n) d := ⟨z,hz⟩
    change fwd d (Last F n).subtype (cl d y) ∈ W
    rw [last_fwd,← fwd_fwd]
    exact ⟨_,rfl⟩
  intro x
  obtain ⟨z,rfl⟩ := cl_surj d x
  exact (chain_iff z.property).mp (hc z.property)

theorem lift_to_rank [Infinite F] (hd : 0 < d) (hn : d ≤ n)
    (x : Level F d m) : ∃ y : Level F d n, put n y = put m x := by
  rcases le_total m n with h|h
  · exact ⟨_,full_pad h x⟩
  induction m,h using Nat.le_induction with
  | base => exact ⟨_,rfl⟩
  | succ k h ih =>
    obtain ⟨z,rfl⟩ := pad_surj hd (hn.trans h) x
    rw [full_pad]
    exact ih z

theorem stable_surj [Infinite F] (hd : 0 < d) (hn : d ≤ n) :
    Function.Surjective (put (F := F) (d := d) n) := by
  intro x
  obtain ⟨m,y,rfl⟩ := full_cover x
  exact lift_to_rank hd hn y

#print axioms last_entry
#print axioms last_preserves
#print axioms last_trivial
#print axioms last_fwd
#print axioms pad_surj
#print axioms lift_to_rank
#print axioms stable_surj

end WeightProof.Frame

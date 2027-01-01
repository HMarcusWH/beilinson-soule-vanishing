import FrameStability
import FrameInject

/-!
Padding reflects boundaries from ranks strictly above the degree.
The source-rank condition is separate from the generation range.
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

open WeightProof.Integral

theorem pad_last (F : Type) [Field F] (n : ℕ) (g : Single F n) :
    SquareGL.pad F (Nat.le_succ n) g ∈ Last F n := by
  let f := MonoidHom.id (Single F n)
  let t : Single F n →* Single F 1 := 1
  have he : SquareGL.pad F (Nat.le_succ n) g = join f t g := SquareGL.pad_add g 1
  change _ ∈ fixers (vectors F (n+1)) (axes F [Fin.last n])
  rw [fixed_rows,he]
  intro i hi j
  have ei : i = (0 : Fin 1).natAdd n := by
    rw [List.mem_singleton] at hi
    rw [hi]
    exact Fin.ext (by simp)
  rw [ei]
  cases j using Fin.addCases with
  | left j =>
    rw [join_RL,one_apply,ite_eq_right]
    exact fun h => (by have := congrArg Fin.val h;simp at this;omega)
  | right j =>
    rw [join_RR]
    change (1 : Mat F 1) _ _ = _
    simp [one_apply]

def liftPad (F : Type) [Field F] (n : ℕ) : Single F n →* Last F n :=
  (SquareGL.pad F (Nat.le_succ n)).codRestrict _ (pad_last F n)

theorem forget_pad (F : Type) [Field F] (n : ℕ) :
    (forget F n).comp (liftPad F n) = MonoidHom.id _ := by
  refine MonoidHom.ext fun a => Units.ext ?_
  ext i j
  change (SquareGL.pad F (Nat.le_succ n) a).val (i.castAdd 1) (j.castAdd 1) = a.val i j
  rw [SquareGL.pad_add a 1]
  exact Mat.block_LL (a.val,(1 : Mat F 1)) i j

theorem pad_inj [Infinite F] (hd : 0 < d) (hn : d < n) :
    Function.Injective (fwd d (SquareGL.pad F (Nat.le_succ n))) := by
  have hi := stabilizer_inj hd (rows_room F (by omega : d+1 < n+1))
    (vector_exchanges F (by omega)) (last_base F n)
  intro x y he
  have hh : fwd d (liftPad F n) x = fwd d (liftPad F n) y := hi (by
    rw [fwd_fwd,fwd_fwd]
    exact he)
  have he' := congrArg (fwd d (forget F n)) hh
  rwa [fwd_fwd,fwd_fwd,forget_pad,fwd_id,fwd_id] at he'

theorem pad_inj_many [Infinite F] (hd : 0 < d) (hn : d < n) (hm : n ≤ m) :
    Function.Injective (fwd d (SquareGL.pad F hm)) := by
  induction m,hm using Nat.le_induction with
  | base => rw [SquareGL.pad_refl];exact fun x y h => by rwa [fwd_id,fwd_id] at h
  | succ k h ih =>
    rw [← SquareGL.pad_comp_pad (R := F) h (Nat.le_succ k)]
    intro x y he
    rw [← fwd_fwd,← fwd_fwd] at he
    exact ih (pad_inj hd (hn.trans_le h) he)

theorem stable_inj [Infinite F] (hd : 0 < d) (hn : d < n) :
    Function.Injective (put (F := F) (d := d) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨m,hm,he⟩ := (full_ker x).mp hx
  exact pad_inj_many hd hn hm (he.trans (map_zero _).symm)

#print axioms pad_last
#print axioms forget_pad
#print axioms pad_inj
#print axioms pad_inj_many
#print axioms stable_inj

end WeightProof.Frame

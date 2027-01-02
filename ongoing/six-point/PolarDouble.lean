import PolarPermute

/-!
Direct sum, simultaneous doubling and compatibility with padding.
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

variable {l k t : ℕ}

theorem pad_join (h : n ≤ m) (f : G →* Single F n) :
    Permuted ((SquareGL.pad F h).comp f)
      (join f (1 : G →* Single F (m-n))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact perm_same (MonoidHom.ext fun a => SquareGL.pad_add (f a) k)

theorem join_pad (h : n ≤ m) (v : l ≤ k) (f : G →* Single F n) (g : G →* Single F l) :
    Permuted (join ((SquareGL.pad F h).comp f) ((SquareGL.pad F v).comp g))
      ((SquareGL.pad F (Nat.add_le_add h v)).comp (join f g)) := by
  refine perm_trans (perm_join (pad_join h f) (pad_join v g)) ?_
  refine perm_trans (perm_middle ..) ?_
  refine perm_trans ?_ (perm_symm (pad_join _ _))
  apply perm_join (perm_refl _)
  have he : m+k-(n+l) = m-n+(k-l) := by omega
  rw [he]
  apply perm_same
  apply MonoidHom.ext
  intro a
  exact map_one (SquareGL.block F (m-n) (k-l))

def twice (F : Type) [Field F] (n : ℕ) : Single F n →* Single F (n+n) :=
  join (MonoidHom.id _) (MonoidHom.id _)

theorem twice_pad (u : n ≤ m) :
    Permuted ((twice F m).comp (SquareGL.pad F u))
      ((SquareGL.pad F (Nat.add_le_add u u)).comp (twice F n)) :=
  join_pad u u (MonoidHom.id _) (MonoidHom.id _)

set_option maxHeartbeats 650000 in
theorem block_pad (u : n ≤ m) :
    Permuted ((SquareGL.block F m m).comp (padPair F u))
      ((SquareGL.pad F (Nat.add_le_add u u)).comp (SquareGL.block F n n)) :=
  join_pad u u (MonoidHom.fst (Single F n) (Single F n)) (MonoidHom.snd (Single F n) (Single F n))

def twicePair (F : Type) [Field F] (n : ℕ) : Duo F n →* Duo F (n+n) :=
  (twice F n).prodMap (twice F n)

theorem twicePair_pad (F : Type) [Field F] (u : n ≤ m) :
    fwd d ((twicePair F m).comp (padPair F u)) =
      fwd d ((padPair F (Nat.add_le_add u u)).comp (twicePair F n)) := by
  obtain ⟨b,hb⟩ := perm_conj (twice_pad (F := F) u)
  exact fwd_conj _ _ (b,b) (fun a => Prod.ext (hb a.1) (hb a.2))

theorem double_compat (F : Type) [Field F] (n m : ℕ) (u : n ≤ m) (x : Level F d n) :
    induced (twice F m) (fwd d (SquareGL.pad F u) x) = induced (twice F n) x := by
  rw [induced,LinearMap.comp_apply,fwd_fwd,perm_fwd (twice_pad u),← fwd_fwd,full_pad]
  rfl

theorem merge_compat (F : Type) [Field F] (n m : ℕ) (u : n ≤ m) (x : PairStage F d n) :
    induced (SquareGL.block F m m) (fwd d (padPair F u) x) =
      induced (SquareGL.block F n n) x := by
  rw [induced,LinearMap.comp_apply,fwd_fwd,perm_fwd (block_pad u),← fwd_fwd,full_pad]
  rfl

def double (F : Type) [Field F] (d : ℕ) : Space F d →ₗ[ℚ] Space F d :=
  liftFull (fun n => induced (twice F n)) (double_compat F)

def merge (F : Type) [Field F] (d : ℕ) : Pairs F d →ₗ[ℚ] Space F d :=
  liftPair (fun n => induced (SquareGL.block F n n)) (merge_compat F)

def bothDouble (F : Type) [Field F] (d : ℕ) : Pairs F d →ₗ[ℚ] Pairs F d :=
  liftPair (fun n => (pairAt (n+n)).comp (fwd d (twicePair F n))) (by
    intro n m u x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,fwd_fwd,twicePair_pad F u,← fwd_fwd,pair_pad])

theorem double_apply (x : Level F d n) :
    double F d (put n x) = put (n+n) (fwd d (twice F n) x) := by
  rw [double,liftFull_apply]
  rfl

theorem merge_apply (x : PairStage F d n) :
    merge F d (pairAt n x) = put (n+n) (fwd d (SquareGL.block F n n) x) := by
  rw [merge,liftPair_apply]
  rfl

theorem bothDouble_apply (x : PairStage F d n) :
    bothDouble F d (pairAt n x) = pairAt (n+n) (fwd d (twicePair F n) x) := by
  rw [bothDouble,liftPair_apply]
  rfl

set_option maxHeartbeats 650000 in
theorem double_merge (x : Pairs F d) :
    double F d (merge F d x) = merge F d (bothDouble F d x) := by
  obtain ⟨n,y,rfl⟩ := pair_cover x
  have hp : Permuted ((twice F (n+n)).comp (SquareGL.block F n n))
      ((SquareGL.block F (n+n) (n+n)).comp (twicePair F n)) :=
    perm_middle (MonoidHom.fst (Single F n) (Single F n)) (MonoidHom.snd (Single F n) (Single F n)) (MonoidHom.fst (Single F n) (Single F n)) (MonoidHom.snd (Single F n) (Single F n))
  rw [merge_apply,double_apply,bothDouble_apply,merge_apply,fwd_fwd,fwd_fwd,perm_fwd hp]

#print axioms pad_join
#print axioms join_pad
#print axioms twice_pad
#print axioms block_pad
#print axioms twicePair_pad
#print axioms double_compat
#print axioms merge_compat
#print axioms double_apply
#print axioms merge_apply
#print axioms bothDouble_apply
#print axioms double_merge

end WeightProof.Polar

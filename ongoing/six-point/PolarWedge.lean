import PolarPermute

/-!
The three basis sectors of the alternating square of a direct sum.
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


def withinL (m : ℕ) (i : WedgeIndex n) : WedgeIndex (n+m) :=
  ⟨(i.val.1.castAdd m,i.val.2.castAdd m),by
    change i.val.1.castAdd m < i.val.2.castAdd m
    exact i.prop⟩

def between (i : Fin n × Fin m) : WedgeIndex (n+m) :=
  ⟨(i.1.castAdd m,i.2.natAdd n),by
    change i.1.val < n + i.2.val
    omega⟩

def withinR (n : ℕ) (i : WedgeIndex m) : WedgeIndex (n+m) :=
  ⟨(i.val.1.natAdd n,i.val.2.natAdd n),by
    change i.val.1.natAdd n < i.val.2.natAdd n
    exact Nat.add_lt_add_left i.prop n⟩

def combine (n m : ℕ) : WedgeIndex n ⊕ (Fin n × Fin m) ⊕ WedgeIndex m →
    WedgeIndex (n+m) :=
  Sum.elim (withinL m) (Sum.elim between (withinR n))

theorem combine_bijective (n m : ℕ) : Function.Bijective (combine n m) := by
  constructor
  · rintro (⟨⟨a,b⟩,h⟩|⟨a,b⟩|⟨⟨a,b⟩,h⟩) (⟨⟨u,v⟩,e⟩|⟨u,v⟩|⟨⟨u,v⟩,e⟩) h1 <;>
      simp [combine,withinL,between,withinR,Fin.ext_iff,-Fin.natAdd_eq_addNat] at h1 ⊢ <;>
      first | exact h1 | omega
  · rintro ⟨⟨a,b⟩,h⟩
    change a < b at h
    cases a using Fin.addCases with
    | left i =>
      cases b using Fin.addCases with
      | left j => exact ⟨.inl ⟨(i,j),h⟩,rfl⟩
      | right j => exact ⟨.inr (.inl (i,j)),rfl⟩
    | right i =>
      cases b using Fin.addCases with
      | left j => change n + i.val < j.val at h; omega
      | right j => exact ⟨.inr (.inr ⟨(i,j),show i < j by exact Nat.lt_of_add_lt_add_left h⟩),rfl⟩

def wedgeJoin (n m : ℕ) : Fin (wedgeRank n + (n*m + wedgeRank m)) ≃ Fin (wedgeRank (n+m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (wedgeEquiv n).symm (finSumFinEquiv.symm.trans
    (Equiv.sumCongr finProdFinEquiv.symm (wedgeEquiv m).symm))).trans
      ((Equiv.ofBijective (combine n m) (combine_bijective n m)).trans (wedgeEquiv (n+m))))

theorem wedgeJoin_left (m : ℕ) (i : WedgeIndex n) :
    wedgeJoin n m ((wedgeEquiv n i).castAdd (n*m+wedgeRank m)) =
      wedgeEquiv (n+m) (withinL m i) := by
  simp [wedgeJoin,combine,-Fin.natAdd_eq_addNat]

theorem wedgeJoin_between (i : Fin n × Fin m) :
    wedgeJoin n m (((finProdFinEquiv i).castAdd (wedgeRank m)).natAdd (wedgeRank n)) =
      wedgeEquiv (n+m) (between i) := by
  simp [wedgeJoin,combine,-Fin.natAdd_eq_addNat]

theorem wedgeJoin_right (n : ℕ) (i : WedgeIndex m) :
    wedgeJoin n m (((wedgeEquiv m i).natAdd (n*m)).natAdd (wedgeRank n)) =
      wedgeEquiv (n+m) (withinR n i) := by
  simp [wedgeJoin,combine,-Fin.natAdd_eq_addNat]


theorem sectors (i : Fin (wedgeRank n + (n*m+wedgeRank m))) :
    (∃ j, i = (wedgeEquiv n j).castAdd (n*m+wedgeRank m)) ∨
    (∃ j : Fin n × Fin m, i = ((finProdFinEquiv j).castAdd (wedgeRank m)).natAdd (wedgeRank n)) ∨
    ∃ j, i = ((wedgeEquiv m j).natAdd (n*m)).natAdd (wedgeRank n) := by
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,rfl⟩ := (wedgeEquiv n).surjective i
    exact .inl ⟨j,rfl⟩
  | right i =>
    cases i using Fin.addCases with
    | left i =>
      obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective i
      exact .inr (.inl ⟨j,rfl⟩)
    | right i =>
      obtain ⟨j,rfl⟩ := (wedgeEquiv m).surjective i
      exact .inr (.inr ⟨j,rfl⟩)

theorem perm_wedge_join (f : G →* Single F n) (g : G →* Single F m) :
    Permuted (join (exterior f) (join (tens f g) (exterior g))) (exterior (join f g)) := by
  refine ⟨wedgeJoin n m,?_⟩
  intro a i j
  rcases sectors i with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases sectors j with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp only [wedgeJoin_left,wedgeJoin_between,wedgeJoin_right,exterior_entry,
      withinL,between,withinR,join_LL,join_LR,join_RL,join_RR,tens_entry,zero_mul,mul_zero,sub_zero]

#print axioms combine_bijective
#print axioms wedgeJoin_left
#print axioms wedgeJoin_between
#print axioms wedgeJoin_right
#print axioms sectors
#print axioms perm_wedge_join

end WeightProof.Polar

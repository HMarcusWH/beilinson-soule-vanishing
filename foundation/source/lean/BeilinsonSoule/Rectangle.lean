module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel

/-!
The distinguished-pair argument. A row is indexed by H and a choice of
points in its two fibres by x,z. The supports may be sparse. The three
partitions of a quadruple are only required for the original slots, with
a common third entry g. We prove the doubled identity in an arbitrary
abelian group so that it applies also to a quotient by triangle columns.
-/

@[expose] public section

namespace BeilinsonSoule.Rectangle

variable {X H A B ι : Type*} [AddCommGroup A] [AddCommGroup B]

def Grid (R : H → X → X → Prop) (x u z v : X) :=
  ∃ h, R h x z ∧ R h x v ∧ R h u z ∧ R h u v

structure Support (X H : Type*) where
  old : H → X → X → Prop
  all : H → X → X → Prop
  tr : H → H
  g : X
  sub : ∀ h x z, old h x z → all h x z
  cross : ∀ h x z u v, old h x z → old h u v → old h u z
  transpose : ∀ h x z, all h x z → all (tr h) z x
  partitions : ∀ h x y, old h x y → ∃ v, Grid all x y g v ∧
    Grid all x g y v ∧ Grid all x v y g

structure Test (S : Support X H) (F : H → X → X → A) where
  D : X → X → X → A
  aux : X → X
  reflect : ∀ h x z, S.all h x z → F h x z = F (S.tr h) z x
  rev : ∀ x z, D x (aux x) z = -D x z (aux x)
  triangle : ∀ h x z v, S.all h x z → S.all h x v →
    F h x z - F h x v + D x v (aux x) + D x (aux x) z = 0

namespace Test

variable {S : Support X H} {F : H → X → X → A} (t : Test S F)

def a (x z : X) := t.D x z (t.aux x)
def f (x z : X) := t.a x z - t.a z x
def slot (x z : X) := t.a x z + t.a x z - t.f x S.g - t.f x S.g

theorem col {h : H} {x z v : X} (hz : S.all h x z) (hv : S.all h x v) :
    t.a x z - t.a x v = F h x z - F h x v := by
  have e := t.triangle h x z v hz hv
  rw [t.rev, ← sub_eq_add_neg, sub_eq_zero] at e
  unfold a
  rw [← e]
  abel

theorem row {h : H} {x u z : X} (hx : S.all h x z) (hu : S.all h u z) :
    t.a z x - t.a z u = F h x z - F h u z := by
  rw [t.reflect h x _ hx, t.reflect h u _ hu]
  exact t.col (S.transpose _ _ _ hx) (S.transpose _ _ _ hu)

theorem rect {x u z v : X} (r : Grid S.all x u z v) :
    t.f x z - t.f x v - t.f u z + t.f u v = 0 := by
  obtain ⟨h, p, q, m, n⟩ := r
  calc
    _ = (t.a x z - t.a x v) - (t.a u z - t.a u v) -
        (t.a z x - t.a z u) + (t.a v x - t.a v u) := by unfold f; abel
    _ = 0 := by rw [t.col p q, t.col m n, t.row p m, t.row q n]; abel

theorem skew (x y : X) : t.f y x = -t.f x y := by unfold f; abel

theorem doubled {h : H} {x y : X} (p : S.old h x y) :
    (t.f x y + t.f x y) - t.f x S.g - t.f x S.g + t.f y S.g + t.f y S.g = 0 := by
  obtain ⟨v, h₁, h₂, h₃⟩ := S.partitions _ _ _ p
  have e₁ := t.rect h₁
  have e₂ := t.rect h₂
  have e₃ := t.rect h₃
  rw [t.skew y S.g] at e₂
  rw [t.skew y v, t.skew S.g v] at e₃
  calc
    _ = -(t.f x S.g - t.f x v - t.f y S.g + t.f y v) +
        (t.f x y - t.f x v - -t.f y S.g + t.f S.g v) +
        (t.f x y - t.f x S.g - -t.f y v + -t.f S.g v) := by abel
    _ = 0 := by rw [e₁, e₂, e₃]; simp

theorem symm_slot {h : H} {x y : X} (p : S.old h x y) :
    t.slot x y = t.slot y x := by
  apply sub_eq_zero.mp
  calc
    _ = (t.f x y + t.f x y) - t.f x S.g - t.f x S.g + t.f y S.g + t.f y S.g := by unfold slot f; abel
    _ = 0 := by rw [t.doubled p]

def residual (h : H) (x z : X) := F h x z + F h x z - t.slot x z

theorem same {h : H} {x z u v : X} (p : S.old h x z) (q : S.old h u v) :
    t.residual h x z = t.residual h u v := by
  have m := S.cross _ _ _ _ _ p q
  have hp := S.sub _ _ _ p
  have hm := S.sub _ _ _ m
  have hq := S.sub _ _ _ q
  have e : t.residual h x z = t.residual h u z := by
    apply sub_eq_zero.mp
    unfold residual
    rw [t.symm_slot p, t.symm_slot m]
    calc
      _ = F h x z - F h u z - (t.a z x - t.a z u) +
          (F h x z - F h u z - (t.a z x - t.a z u)) := by unfold slot; abel
      _ = 0 := by rw [t.row hp hm]; abel
  rw [e]
  apply sub_eq_zero.mp
  calc
    _ = F h u z - F h u v - (t.a u z - t.a u v) +
        (F h u z - F h u v - (t.a u z - t.a u v)) := by unfold residual slot; abel
    _ = 0 := by rw [t.col hm hq]; abel

theorem split :
    ∃ b : H → A, ∀ h x z, S.old h x z → F h x z + F h x z = t.slot x z + b h := by
  have ex (h : H) : ∃ c : A, ∀ x z, S.old h x z → t.residual h x z = c := by
    by_cases h₀ : ∃ x z, S.old h x z
    · obtain ⟨u, v, p⟩ := h₀
      exact ⟨_, fun _ _ q => t.same q p⟩
    · exact ⟨0, fun x z q => (h₀ ⟨x, z, q⟩).elim⟩
  choose b hb using ex
  refine ⟨b, fun h x z p => ?_⟩
  rw [← hb h x z p]
  unfold residual
  abel

include t in
/-- Weights may be any additive maps. A quotient by triangle differences
may have torsion, so the conclusion keeps its factor two. -/
theorem annihilate (s : Finset ι) (h : ι → H) (x z : ι → X) (w : ι → A →+ B)
    (support : ∀ i ∈ s, S.old (h i) (x i) (z i))
    (rows : ∀ b : H → A, ∑ i ∈ s, w i (b (h i)) = 0)
    (slots : ∀ a : X → X → A, ∑ i ∈ s, w i (a (x i) (z i)) = 0) :
    (∑ i ∈ s, w i (F (h i) (x i) (z i))) + (∑ i ∈ s, w i (F (h i) (x i) (z i))) = 0 := by
  obtain ⟨b, hb⟩ := t.split
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ s, (w i (t.slot (x i) (z i)) + w i (b (h i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← map_add, hb _ _ _ (support i hi), map_add]
    _ = 0 := by rw [Finset.sum_add_distrib, slots, rows, add_zero]

end Test

/-- A common third vertex in one slot cancels both added edge sums.
E is allowed to be a difference of two complete triples. -/
theorem cone (s : Finset ι) (m n : ι → X) (w : ι → A →+ B)
    (balanced : ∀ a : X → A, ∑ i ∈ s, w i (a (m i) - a (n i)) = 0)
    (E : X → X → A) (t : X) :
    ∑ i ∈ s, w i (E (m i) (n i) - (E (m i) t - E (n i) t)) =
      ∑ i ∈ s, w i (E (m i) (n i)) := by
  simp only [map_sub, Finset.sum_sub_distrib] at *
  rw [balanced (fun x => E x t), sub_zero]

end BeilinsonSoule.Rectangle

#print axioms BeilinsonSoule.Rectangle.Test.annihilate
#print axioms BeilinsonSoule.Rectangle.cone

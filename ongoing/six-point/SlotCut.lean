import SlotCopies

/-!
An increasing family of coordinate projections. A wide operator uses finitely many blocks.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]

open WeightProof.Pass

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

abbrev Rail (V : Type) := ℕ → V

abbrev Op (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  Module.End F (Rail V)


def cut (F V : Type) [Field F] [AddCommGroup V] [Module F V] (n : ℕ) : Op F V where
  toFun x i := if i < n then x i else 0
  map_add' x y := by funext i; by_cases h : i < n <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i < n <;> simp [h]

theorem cut_apply (n : ℕ) (x : Rail V) (i : ℕ) :
    cut F V n x i = if i < n then x i else 0 := rfl

theorem cut_le {m n : ℕ} (h : m ≤ n) : Holds (cut F V n) (cut F V m) := by
  constructor <;> ext x i <;> by_cases hi : i < m
  all_goals first
    | simp only [Module.End.mul_apply,cut_apply,ite_eq_left hi,ite_eq_left (lt_of_lt_of_le hi h)]
    | simp [Module.End.mul_apply,cut_apply,hi]

theorem cut_self (n : ℕ) : cut F V n * cut F V n = cut F V n :=
  (cut_le le_rfl).1

theorem holds_trans {e f x : R} (h : Holds f e) (h' : Holds e x) : Holds f x :=
  ⟨calc
     _ = f * (e*x) := by rw [h'.1]
     _ = _ := by rw [← mul_assoc,h.1,h'.1],
   calc
     _ = x*e*f := by rw [h'.2]
     _ = _ := by rw [mul_assoc,h.2,h'.2]⟩

def Wide (x : Op F V) := ∃ n, Holds (cut F V n) x

theorem common {x y : Op F V} (hx : Wide x) (hy : Wide y) :
    ∃ n, Holds (cut F V n) x ∧ Holds (cut F V n) y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨max i j,holds_trans (cut_le (le_max_left _ _)) hi,
    holds_trans (cut_le (le_max_right _ _)) hj⟩

theorem wide_cut (n : ℕ) : Wide (cut F V n) := ⟨n,cut_le le_rfl⟩

theorem wide_zero : Wide (0 : Op F V) := ⟨0,by simp [Holds]⟩

theorem wide_add {x y : Op F V} (hx : Wide x) (hy : Wide y) : Wide (x+y) := by
  obtain ⟨n,h,k⟩ := common hx hy
  exact ⟨n,by simp only [Holds,mul_add,add_mul,h.1,h.2,k.1,k.2,and_self]⟩

theorem wide_sub {x y : Op F V} (hx : Wide x) (hy : Wide y) : Wide (x-y) := by
  obtain ⟨n,h,k⟩ := common hx hy
  exact ⟨n,by simp only [Holds,mul_sub,sub_mul,h.1,h.2,k.1,k.2,and_self]⟩

theorem wide_mul {x y : Op F V} (hx : Wide x) (hy : Wide y) : Wide (x*y) := by
  obtain ⟨n,h,k⟩ := common hx hy
  exact ⟨n,by rw [Holds,← mul_assoc,h.1,mul_assoc x y,k.2]; exact ⟨rfl,rfl⟩⟩

def Proper (a : Op F V) := ∀ x, Wide x → Wide (a*x) ∧ Wide (x*a)

theorem proper_wide {a : Op F V} (ha : Wide a) : Proper a :=
  fun _ h => ⟨wide_mul ha h,wide_mul h ha⟩

theorem proper_one : Proper (1 : Op F V) :=
  fun _ h => ⟨by rwa [one_mul],by rwa [mul_one]⟩

theorem proper_mul {a b : Op F V} (ha : Proper a) (hb : Proper b) : Proper (a*b) := by
  intro x hx
  rw [mul_assoc,← mul_assoc x]
  exact ⟨(ha _ (hb x hx).1).1,(hb _ (ha x hx).2).2⟩

theorem proper_add {a b : Op F V} (ha : Proper a) (hb : Proper b) : Proper (a+b) := by
  intro x hx
  rw [add_mul,mul_add]
  exact ⟨wide_add (ha x hx).1 (hb x hx).1,wide_add (ha x hx).2 (hb x hx).2⟩

theorem proper_sub {a b : Op F V} (ha : Proper a) (hb : Proper b) : Proper (a-b) := by
  intro x hx
  rw [sub_mul,mul_sub]
  exact ⟨wide_sub (ha x hx).1 (hb x hx).1,wide_sub (ha x hx).2 (hb x hx).2⟩

#print axioms cut_apply
#print axioms cut_le
#print axioms cut_self
#print axioms holds_trans
#print axioms common
#print axioms wide_cut
#print axioms wide_zero
#print axioms wide_add
#print axioms wide_sub
#print axioms wide_mul
#print axioms proper_wide
#print axioms proper_one
#print axioms proper_mul
#print axioms proper_add
#print axioms proper_sub

end WeightProof.Socket

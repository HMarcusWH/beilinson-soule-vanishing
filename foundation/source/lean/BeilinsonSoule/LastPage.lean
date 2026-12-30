module

public import BeilinsonSoule.WordTests

/-!
Numerical page restrictions and the vector space argument of RATIONAL-FIELDS.md.
These are conditional on the specified weights, lifts and page data.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.LastPage

def Slot (q i a : ℕ) : Prop :=
  0 < a ∧ a ≤ i ∧ (a < q → i < 2 * a)

def Mixed (q s t : ℕ) : Prop :=
  ∃ a b, Slot q s a ∧ Slot q t b ∧ a + b = q + 1

theorem two {q n s t : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n)
    (hs : n + 1 ≤ s + t) (h : Mixed q s t) :
    (s = 1 ∧ n ≤ t) ∨ (t = 1 ∧ n ≤ s) := by
  obtain ⟨a,b,⟨_,_,_⟩,⟨_,_,_⟩,_⟩ := h
  omega

theorem outgoing {q n i s t : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n)
    (hi : 2 ≤ i) (hs : s + i = n + 2) (ht : t + 1 = i) (h : Mixed q s t) :
    (i = 2 ∧ s = n ∧ t = 1) ∨ (i = n + 1 ∧ s = 1 ∧ t = n) := by
  have := two hq hn (s := s) (t := t) (by omega) h
  omega

theorem incoming {q n i s t a b : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n)
    (hi : 2 ≤ i) (hs : s = a + i) (ht : t + i = b + 1)
    (ha : a + b = n + 1) (h : Mixed q s t) (k : Mixed q a b) :
    i = n ∧ s = n + 1 ∧ t = 1 ∧ a = 1 ∧ b = n := by
  have := two hq hn (s := s) (t := t) (by omega) h
  have := two hq hn (s := a) (t := b) (by omega) k
  omega

theorem below {q n : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n)
    (h : Slot q (n - 2) (q - 1)) : False := by
  unfold Slot at h
  omega

structure Pages (V A T D C M : Type*) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup A] [Module ℚ A] [AddCommGroup T] [Module ℚ T]
    [AddCommGroup D] [Module ℚ D] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup M] [Module ℚ M] where
  products : Submodule ℚ V
  j : V →ₗ[ℚ] A
  d : A →ₗ[ℚ] T
  z : T →ₗ[ℚ] A
  p : A →ₗ[ℚ] D
  last : LinearMap.ker d →ₗ[ℚ] C
  m : C →ₗ[ℚ] M
  first : ∀ t, d (z t) = t
  survives : ∀ v, d (j v) = 0
  kerEdge : ∀ v, j v = 0 ↔ v ∈ products
  onto : Function.Surjective p
  units : ∀ a, p a = 0 ↔ ∃ t, z t = a
  stable : ∀ a, last a = 0 ↔ ∃ v, j v = a.val
  target : ∀ c, m c = 0 ↔ ∃ a, last a = c

namespace Pages

variable {V A T D C M : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup A] [Module ℚ A] [AddCommGroup T] [Module ℚ T]
    [AddCommGroup D] [Module ℚ D] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup M] [Module ℚ M] (S : Pages V A T D C M)

theorem pz (t : T) : S.p (S.z t) = 0 := (S.units _).mpr ⟨_,rfl⟩

def part : A →ₗ[ℚ] LinearMap.ker S.d :=
  (LinearMap.id - S.z.comp S.d).codRestrict _ (fun a => by
    change S.d (a - S.z (S.d a)) = 0
    rw [map_sub,S.first,sub_self])

theorem image (a : A) : S.p (S.part a).val = S.p a := by
  change S.p (a - S.z (S.d a)) = _
  rw [map_sub,S.pz,sub_zero]

theorem unique {a b : LinearMap.ker S.d} (h : S.p a.val = S.p b.val) : a = b := by
  have ha : S.d a.val = 0 := a.property
  have hb : S.d b.val = 0 := b.property
  obtain ⟨t,ht⟩ := (S.units _).mp (show S.p (a.val-b.val) = 0 by rw [map_sub,h,sub_self])
  have ht0 : t = 0 := by
    calc
      t = S.d (S.z t) := (S.first t).symm
      _ = 0 := by rw [ht,map_sub,ha,hb,sub_self]
  rw [ht0,map_zero] at ht
  exact Subtype.ext (sub_eq_zero.mp ht.symm)

theorem inverse_exists :
    ∃ r : D →ₗ[ℚ] LinearMap.ker S.d, ∀ b, S.p (r b).val = b := by
  obtain ⟨s,hs⟩ := S.p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr S.onto)
  refine ⟨S.part.comp s,fun b => ?_⟩
  rw [LinearMap.comp_apply,S.image]
  exact DFunLike.congr_fun hs b

def back : D →ₗ[ℚ] LinearMap.ker S.d := Classical.choose S.inverse_exists

theorem right (b : D) : S.p (S.back b).val = b := Classical.choose_spec S.inverse_exists b

theorem left (a : LinearMap.ker S.d) : S.back (S.p a.val) = a :=
  S.unique (S.right _)

def delta : D →ₗ[ℚ] C := S.last.comp S.back

theorem first_exact (v : V) : S.p (S.j v) = 0 ↔ v ∈ S.products := by
  rw [← S.kerEdge]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (S.units _).mp h
    have ht0 : t = 0 := (S.first t).symm.trans (by rw [ht,S.survives])
    rw [← ht,ht0,map_zero]
  · intro h
    rw [h,map_zero]

theorem middle_exact (b : D) :
    S.delta b = 0 ↔ ∃ v, S.p (S.j v) = b := by
  change S.last (S.back b) = 0 ↔ _
  rw [S.stable]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v, by rw [hv,S.right]⟩
  · rintro ⟨v,hv⟩
    let a : LinearMap.ker S.d := ⟨S.j v,S.survives v⟩
    have e : a = S.back b := S.unique (hv.trans (S.right b).symm)
    exact ⟨v, congrArg (fun x : LinearMap.ker S.d => x.val) e⟩

theorem last_exact (c : C) :
    S.m c = 0 ↔ ∃ b, S.delta b = c := by
  rw [S.target]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨S.p a.val, by rw [delta, LinearMap.comp_apply,S.left]⟩
  · rintro ⟨b,hb⟩
    exact ⟨S.back b,hb⟩

end Pages
end BeilinsonSoule.LastPage

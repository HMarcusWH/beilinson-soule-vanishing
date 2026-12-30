module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Card

/-!
Reducing a relation between words to relations on bounded sets of names.
The result only uses a permutation action and linearity. Start with
terms of width d. A relation uses at most 2d names at a time after
decomposition, and all pieces use names from the original support.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Names

open Finset

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- Endomorphisms representing transpositions on the set of names. -/
structure Action (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] where
  act : ℕ → ℕ → V →ₗ[R] V
  conjugate : ∀ a b i j x, act a b (act i j x) =
    act (Equiv.swap a b i) (Equiv.swap a b j) (act a b x)

namespace Action

variable (A : Action R V)

/-- F contains fixed parameters, S contains names counted against the bound. -/
def On (F S : Finset ℕ) : Submodule R V where
  carrier := {x | ∀ a b, a ∉ F → b ∉ F → a ∉ S → b ∉ S → A.act a b x = x}
  zero_mem' := fun _ _ _ _ _ _ => map_zero _
  add_mem' := by
    intro x y hx hy a b ha hb ia ib
    rw [map_add, hx a b ha hb ia ib, hy a b ha hb ia ib]
  smul_mem' := by
    intro r x hx a b ha hb ia ib
    rw [map_smul, hx a b ha hb ia ib]

def Width (F : Finset ℕ) (d : ℕ) (S : Finset ℕ) : Submodule R V :=
  Submodule.span R {x | ∃ T ⊆ S, T.card ≤ d ∧ x ∈ A.On F T}

def Stable (E : Finset ℕ) (K : Submodule R V) : Prop :=
  ∀ a b, a ∉ E → b ∉ E → ∀ x ∈ K, A.act a b x ∈ K

variable {A} {F E S T : Finset ℕ} {d : ℕ}

theorem piece {x : V} (h : x ∈ A.On F T) (sub : T ⊆ S) (le : T.card ≤ d) :
    x ∈ A.Width F d S :=
  Submodule.subset_span ⟨T,sub,le,h⟩

theorem on_mono (sub : T ⊆ S) : A.On F T ≤ A.On F S :=
  fun _ h a b ha hb sa sb => h a b ha hb (mt (@sub a) sa) (mt (@sub b) sb)

theorem width_le : A.Width F d S ≤ A.On F S := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨T,sub,_,hx⟩
  exact on_mono sub hx

theorem width_mono (sub : T ⊆ S) : A.Width F d T ≤ A.Width F d S := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨U,hu,hc,hx⟩
  exact piece hx (hu.trans sub) hc

/-- Split by presence of one name. -/
theorem partition {i : ℕ} :
    A.Width F (d+1) (insert i S) ≤ A.Width (insert i F) d S ⊔ A.Width F (d+1) S := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨U,hu,hc,hx⟩
  by_cases h : i ∈ U
  · have sub : U.erase i ⊆ S := by
      intro a ha
      obtain ⟨ne,mem⟩ := mem_erase.mp ha
      exact (mem_insert.mp (hu mem)).resolve_left ne
    have le : (U.erase i).card ≤ d := by rw [card_erase_of_mem h]; omega
    have hx' : x ∈ A.On (insert i F) (U.erase i) := by
      intro a b fa fb sa sb
      simp only [mem_insert, not_or] at fa fb
      exact hx a b fa.2 fb.2 (fun m => sa (mem_erase.mpr ⟨fa.1,m⟩))
        (fun m => sb (mem_erase.mpr ⟨fb.1,m⟩))
    exact (le_sup_left : A.Width (insert i F) d S ≤ _) (piece hx' sub le)
  · have sub : U ⊆ S := by
      intro a ha
      rcases mem_insert.mp (hu ha) with rfl | m
      · exact (h ha).elim
      exact m
    exact (le_sup_right : A.Width F (d+1) S ≤ _) (piece hx sub hc)

theorem raise {i : ℕ} {x : V} (hx : x ∈ A.On (insert i F) T) :
    x ∈ A.On F (insert i T) := by
  intro a b fa fb sa sb
  simp only [mem_insert, not_or] at sa sb
  exact hx a b (by simp [sa.1,fa]) (by simp [sb.1,fb]) sa.2 sb.2

theorem swap_piece {i j : ℕ} (h : i ≠ j) (jf : j ∉ F) (jt : j ∉ T)
    {x : V} (hx : x ∈ A.On (insert i F) T) :
    A.act i j x ∈ A.On F (insert j T) := by
  intro a b fa fb sa sb
  have move (t : ℕ) (ft : t ∉ F) (st : t ∉ insert j T) :
      Equiv.swap i j t ∉ insert i F ∧ Equiv.swap i j t ∉ T := by
    simp only [mem_insert, not_or] at st
    by_cases e : t = i
    · subst t
      simp [Ne.symm h, jf, jt]
    rw [Equiv.swap_apply_of_ne_of_ne e st.1]
    simp [e, ft, st.2]
  obtain ⟨oa,ta⟩ := move a fa sa
  obtain ⟨ob,tb⟩ := move b fb sb
  have e := A.conjugate i j (Equiv.swap i j a) (Equiv.swap i j b) x
  have twice (k : ℕ) : Equiv.swap i j (Equiv.swap i j k) = k :=
    Equiv.swapCore_swapCore ..
  rw [hx _ _ oa ob ta tb, twice, twice] at e
  exact e.symm

def test (A : Action R V) (K : Submodule R V) (i p : ℕ) :=
  K.comap (LinearMap.id - A.act i p : V →ₗ[R] V)

theorem test_mem {K : Submodule R V} {i p : ℕ} {x : V} :
    x ∈ A.test K i p ↔ x - A.act i p x ∈ K := Iff.rfl

theorem test_stable {K : Submodule R V} (hk : A.Stable E K) (i p : ℕ) :
    A.Stable (insert i (insert p E)) (A.test K i p) := by
  intro a b ha hb x hx
  simp only [mem_insert, not_or] at ha hb
  have e := hk a b ha.2.2 hb.2.2 _ (test_mem.mp hx)
  rw [map_sub, A.conjugate a b i p, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.2.1) (Ne.symm hb.2.1)] at e
  exact e

theorem move_test {K : Submodule R V} (hk : A.Stable E K) (fe : F ⊆ E)
    {x : V} {i p j : ℕ} (hp : p ∉ E) (hj : j ∉ E)
    (ip : i ≠ p) (ij : i ≠ j) (pt : p ∉ T) (jt : j ∉ T)
    (h : x ∈ A.On (insert i F) T) (hx : x ∈ A.test K i p) :
    x - A.act i j x ∈ K := by
  have e := hk p j hp hj _ (test_mem.mp hx)
  have f : A.act p j x = x :=
    h p j (by simp [ip.symm, mt (@fe p) hp]) (by simp [ij.symm, mt (@fe j) hj]) pt jt
  rwa [map_sub, A.conjugate p j i p, Equiv.swap_apply_of_ne_of_ne ip ij,
    Equiv.swap_apply_left, f] at e

theorem width_raise {i : ℕ} :
    A.Width (insert i F) d T ≤ A.Width F (d+1) (insert i T) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨U,hu,hc,hx⟩
  exact piece (raise hx) (insert_subset_insert _ hu)
    ((card_insert_le i U).trans (Nat.add_le_add_right hc 1))

theorem width_swap {i j : ℕ} (h : i ≠ j) (jf : j ∉ F) (jt : j ∉ T) :
    A.Width (insert i F) d T ≤ (A.Width F (d+1) (insert j T)).comap (A.act i j) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨U,hu,hc,hx⟩
  exact piece (swap_piece h jf (mt (@hu j) jt) hx) (insert_subset_insert _ hu)
    ((card_insert_le j U).trans (Nat.add_le_add_right hc 1))

theorem reduce_name {K B : Submodule R V} {i p : ℕ}
    (hk : A.Stable E K) (fe : F ⊆ E) (se : Disjoint S E)
    (hi : i ∉ S) (hp : p ∉ E) (ip : i ≠ p) (ps : p ∉ S)
    (many : 2*(d+1) < (insert i S).card)
    (small : ∀ U ⊆ insert i S, U.card ≤ 2*(d+1) → K ⊓ A.Width F (d+1) U ≤ B)
    (sub : T ⊆ S) (le : T.card ≤ 2*d) :
    A.test K i p ⊓ A.Width (insert i F) d T ≤
      (K ⊓ B) ⊔ A.Width F (d+1) S := by
  rintro x ⟨ht,hx⟩
  have lt : T.card < S.card := by rw [card_insert_of_notMem hi] at many; omega
  obtain ⟨j,hj,jt⟩ := exists_mem_notMem_of_card_lt_card lt
  have ij : i ≠ j := by rintro rfl; exact hi hj
  have je := disjoint_left.mp se hj
  have mk : x - A.act i j x ∈ K :=
    move_test hk fe hp je ip ij (mt (@sub p) ps) jt (width_le hx) ht
  have w : A.act i j x ∈ A.Width F (d+1) (insert j T) :=
    width_swap ij (mt (@fe j) je) jt hx
  have js := insert_subset hj sub
  have sz : (insert i (insert j T)).card ≤ 2*(d+1) := by
    have := card_insert_le j T
    have := card_insert_le i (insert j T)
    omega
  have mb : x - A.act i j x ∈ B := by
    apply small _ (insert_subset_insert _ js) sz
    refine ⟨mk, (A.Width _ _ _).sub_mem ?_ ?_⟩
    · exact width_mono (insert_subset_insert _ (subset_insert j T)) (width_raise hx)
    · exact width_mono (subset_insert i _) w
  exact Submodule.mem_sup.mpr ⟨_, ⟨mk,mb⟩, _, width_mono js w, sub_add_cancel _ _⟩

/-- Local tests on subsets of cardinality at most 2d suffice.
The auxiliary name p used in the induction never occurs in the tests. -/
theorem bounded {K B : Submodule R V}
    (hk : A.Stable E K) (fe : F ⊆ E) (se : Disjoint S E)
    (small : ∀ T ⊆ S, T.card ≤ 2*d → K ⊓ A.Width F d T ≤ B) :
    K ⊓ A.Width F d S ≤ B := by
  induction d generalizing K B E F S with
  | zero =>
    have w : A.Width F 0 S ≤ A.Width F 0 ∅ := by
      refine Submodule.span_le.mpr ?_
      rintro x ⟨U, _, hc, hx⟩
      have hU : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      exact piece hx (by rw [hU]) hc
    exact (inf_le_inf_left _ w).trans (small ∅ (empty_subset _) le_rfl)
  | succ d ih =>
    induction S using Finset.induction_on with
    | empty => exact small _ (Subset.refl _) (by simp)
    | @insert i S hi ind =>
      by_cases few : (insert i S).card ≤ 2*(d+1)
      · exact small _ (Subset.refl _) few
      have ie := disjoint_left.mp se (mem_insert_self i S)
      have se' : Disjoint S E := Disjoint.mono_left (subset_insert i _) se
      obtain ⟨p,hp⟩ := Finset.exists_notMem (insert i (S ∪ E))
      simp only [mem_insert, mem_union, not_or] at hp
      have ip : i ≠ p := Ne.symm hp.1
      have ps := hp.2.1
      have pe := hp.2.2
      have ind' : K ⊓ A.Width F (d+1) S ≤ B :=
        ind se' fun T ht => small T (ht.trans (subset_insert i S))
      rintro x ⟨hx,hw⟩
      obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (partition hw)
      have hty : y ∈ A.test K i p := by
        apply test_mem.mpr
        have htz : A.act i p z = z :=
          (width_le hz) i p (mt (@fe i) ie) (mt (@fe p) pe) hi ps
        have h := K.sub_mem hx (hk i p ie pe x hx)
        rwa [← e, map_add, htz, add_sub_add_right_eq_sub] at h
      have se'' : Disjoint S (insert i (insert p E)) := by
        refine disjoint_left.mpr fun a ha => ?_
        simp only [mem_insert, not_or]
        exact ⟨by rintro rfl; exact hi ha, by rintro rfl; exact ps ha, disjoint_left.mp se' ha⟩
      have hy' : y ∈ (K ⊓ B) ⊔ A.Width F (d+1) S :=
        ih (test_stable hk i p) (insert_subset_insert _ (fe.trans (subset_insert p E))) se''
          (fun T hs le => reduce_name hk fe se' hi pe ip ps (lt_of_not_ge few)
            small hs le) ⟨hty,hy⟩
      obtain ⟨b,hb,u,hu,eu⟩ := Submodule.mem_sup.mp hy'
      have e' : b + (u+z) = x := by rw [← add_assoc, eu, e]
      have h' : u+z ∈ K := by
        have h := K.sub_mem hx hb.1
        rwa [← e', add_sub_cancel_left] at h
      rw [← e']
      exact B.add_mem hb.2 (ind' ⟨h', (A.Width _ _ _).add_mem hu hz⟩)

/-- The six-name test for an invariant relation space of triples. -/
theorem six {K B : Submodule R V} (hk : A.Stable ∅ K)
    (small : ∀ T ⊆ S, T.card ≤ 6 → K ⊓ A.Width ∅ 3 T ≤ B) :
    K ⊓ A.Width ∅ 3 S ≤ B :=
  bounded hk (empty_subset _) (by simp) small

theorem span_small {K : Submodule R V}
    (hk : A.Stable E K) (fe : F ⊆ E) (se : Disjoint S E) :
    K ⊓ A.Width F d S =
      Submodule.span R {x | ∃ T ⊆ S, T.card ≤ 2*d ∧ x ∈ K ⊓ A.Width F d T} := by
  apply le_antisymm
  · exact bounded hk fe se fun T hT hcard x hx =>
      Submodule.subset_span ⟨T, hT, hcard, hx⟩
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨T,hT,_,h,hx⟩
    exact ⟨h, width_mono hT hx⟩

/-- Apply the local test to simultaneous constraints and a single, fixed
space of permitted primitives. The latter need not be invariant. -/
theorem simultaneous {U W : Type} [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] (eqs : V →ₗ[R] W) (fill : U →ₗ[R] V)
    (stable : ∀ a b x, eqs x = 0 → eqs (A.act a b x) = 0)
    (small : ∀ T ⊆ S, T.card ≤ 2*d → ∀ x ∈ A.Width ∅ d T,
      eqs x = 0 → ∃ y, fill y = x)
    {x : V} (hx : x ∈ A.Width ∅ d S) (e : eqs x = 0) : ∃ y, fill y = x := by
  have stable' : A.Stable ∅ (LinearMap.ker eqs) := fun a b _ _ x h => stable a b x h
  have h : LinearMap.ker eqs ⊓ A.Width ∅ d S ≤ LinearMap.range fill :=
    bounded stable' (empty_subset _) (by simp)
      (fun T ht hc x hx => small T ht hc x hx.2 hx.1)
  exact h ⟨e,hx⟩

/-- Transpositions in any linear permutation action. -/
def ofPerm (ρ : Equiv.Perm ℕ →* Module.End R V) : Action R V where
  act i j := ρ (Equiv.swap i j)
  conjugate a b i j x := by
    let s := Equiv.swap a b
    have e : s * Equiv.swap i j = Equiv.swap (s i) (s j) * s := by
      ext k
      change s (Equiv.swap i j k) = Equiv.swap (s i) (s j) (s k)
      simp only [Equiv.swap_apply_def, s.injective.eq_iff]
      split_ifs <;> rfl
    have h := congrArg ρ e
    rw [map_mul, map_mul] at h
    exact DFunLike.congr_fun h x

end Action
end BeilinsonSoule.Names

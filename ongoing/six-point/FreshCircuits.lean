import Fresh
import Torus
import WedgeKernel
import Mathlib.GroupTheory.Index

/-!
Remove repeated vertices simultaneously from a cycle and both of its
witnesses. First arrange that the cycle has distinct vertex images under
L on every tuple. Correct its two witnesses by the corresponding
homotopy, then subdivide each relative to its new boundary. The property
of having distinct entries passes to all smaller supports.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.Elimination
open scoped Classical

namespace WeightProof.FreshCircuits

variable {G H : Type} [Group G] [Group H] {d : ℕ} {L J : G →* H}
  {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}

/-- Distinct entries on both witnesses and distinct images on each
cycle tuple, even after applying the possibly noninjective first map. -/
def Clean (d : ℕ) (L : G →* H) (z : Chain G) (a : Chain (G × G)) (b : Chain H) : Prop :=
  (∀ s ∈ z.support, d < (entries (s.map L)).card) ∧
  (∀ s ∈ a.support, d+1 < (entries s).card) ∧
  (∀ s ∈ b.support, d+1 < (entries s).card)

theorem mono {z' : Chain G} {a' : Chain (G × G)} {b' : Chain H}
    (h : Clean d L z a b) (hz : z'.support ⊆ z.support) (ha : a'.support ⊆ a.support)
    (hb : b'.support ⊆ b.support) : Clean d L z' a' b' :=
  ⟨fun _ hs => h.1 _ (hz hs), fun _ hs => h.2.1 _ (ha hs), fun _ hs => h.2.2 _ (hb hs)⟩

private def distinct (d : ℕ) (z : Chain G) : Prop :=
  ∀ s ∈ z.support, d < (entries s).card

omit [Group G] in
private theorem sub {x y : Chain G} (hx : distinct d x) (hy : distinct d y) :
    distinct d (x - y) := by
  intro s hs
  exact (Finset.mem_union.mp (Finsupp.support_sub hs)).elim (hx s) (hy s)

omit [Group G] in
private theorem scale {x : Chain G} (hx : distinct d x) (q : ℚ) : distinct d (q • x) :=
  fun s hs => hx s (Finsupp.support_smul hs)

private theorem image (h : Fresh.Good L d z) : distinct d (push L z) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := Slat.map L) (s := z) hs)
  exact h _ ht

private theorem injective (hj : Function.Injective J) (h : distinct d z) :
    distinct d (push J z) := by
  apply image
  intro s hs
  rw [entries_map, Finset.card_image_of_injective _ hj]
  exact h _ hs

private theorem repair (hf : Fresh.Ample (MonoidHom.id G)) {v : Chain G}
    (hv : v ∈ Graded G (d+1)) (h : distinct d (bd v)) :
    ∃ w ∈ Graded G (d+1), bd w = bd v ∧ distinct (d+1) w := by
  have hb : Fresh.Good (MonoidHom.id G) (d+1-1) (bd v) := by
    intro s hs
    change d < (entries (s.map id)).card
    rw [map_id]
    exact h _ hs
  obtain ⟨p, hp, _, he⟩ := Fresh.relative hf hv hb
  refine ⟨v - bd p, (Graded ..).sub_mem hv (bd_graded hp), by rw [map_sub, bd_bd, sub_zero], ?_⟩
  intro s hs
  have hh := he s hs
  change d + 1 < (entries (s.map id)).card at hh
  rwa [map_id] at hh

/-- Use a coloring of the first image which is compatible with right
translation. Distinctness will hold even after passing to these colors. -/
theorem colored {X : Type} (f : H → X) (hj : Function.Injective J)
    (hi : Fresh.Config (f ∘ L)) (ht : Witness d L J c z a b) :
    ∃ z' a' b', Witness d L J c z' a' b' ∧ Clean d L z' a' b' ∧
      Fresh.Good (f ∘ L) d z' ∧ z - z' ∈ Boundary G d := by
  obtain ⟨hz, ha, hb, ec, ea, eb⟩ := ht
  have hf : Fresh.Ample L := by
    intro S
    obtain ⟨g, h⟩ := hi.1 (S.image f)
    exact ⟨g, fun hg => h (Finset.mem_image.mpr ⟨L g, hg, rfl⟩)⟩
  have hH : Fresh.Ample (MonoidHom.id H) := by
    intro S
    obtain ⟨g, h⟩ := hf S
    exact ⟨L g, h⟩
  have hP : Fresh.Ample (MonoidHom.id (G × G)) := by
    intro S
    obtain ⟨g, h⟩ := hf (S.image (fun p => L p.1))
    exact ⟨(g,1), fun hm => h (Finset.mem_image.mpr ⟨(g,1), hm, rfl⟩)⟩
  have hc : Fresh.Good (f ∘ L) (d-1) (bd z) := by rw [ec]; simp [Fresh.Good]
  obtain ⟨p, hp, _, hcolor⟩ := Fresh.color hi hz hc
  have he : Fresh.Good L d (z - bd p) := by
    intro s hs
    have hh := hcolor s hs
    rw [← map_map, entries_map] at hh
    exact hh.trans_le Finset.card_image_le
  let Z := z - bd p
  have hZ : Z ∈ Cycle G d := (Cycle G d).sub_mem ⟨hz,ec⟩ (boundary_le ⟨p,hp,rfl⟩)
  have hD : distinct d Z := by
    intro s hs
    have hh := he s hs
    rw [entries_map] at hh
    exact hh.trans_le Finset.card_image_le
  let A := a - AbelianGrowth.reduced G p
  have hA : A ∈ Graded (G × G) (d+1) := (Graded ..).sub_mem ha
    ((Graded ..).sub_mem ((Graded ..).sub_mem (push_graded _ hp) (push_graded _ hp))
      (push_graded _ hp))
  have eA : bd A = AbelianGrowth.reduced G Z := by
    unfold A Z
    rw [map_sub, ea, map_sub (AbelianGrowth.reduced G)]
    simp only [AbelianGrowth.reduced, LinearMap.sub_apply, map_sub, bd_push]
  have dA : distinct d (bd A) := by
    rw [eA]
    have h (i : Fin 3) : distinct d (push (inc G i) Z) :=
      injective (Function.LeftInverse.injective (g := proj G i)
        (fun x => DFunLike.congr_fun (retract i) x)) hD
    exact sub (sub (h 0) (h 1)) (h 2)
  let B := b - (push L p - (c : ℚ) • push J p)
  have hB : B ∈ Graded H (d+1) := (Graded ..).sub_mem hb
    ((Graded ..).sub_mem (push_graded _ hp) ((Graded ..).smul_mem _ (push_graded _ hp)))
  have eB : bd B = push L Z - (c : ℚ) • push J Z := by
    unfold B Z
    rw [map_sub, eb, map_sub, map_smul, bd_push, bd_push, map_sub, map_sub, smul_sub,
      sub_sub_sub_comm]
  have dB : distinct d (bd B) := by
    rw [eB]
    exact sub (image he) (scale (injective hj hD) _)
  obtain ⟨A', hA', eA', dA'⟩ := repair hP hA dA
  obtain ⟨B', hB', eB', dB'⟩ := repair hH hB dB
  refine ⟨Z, A', B', ⟨hZ.1, hA', hB', hZ.2, eA'.trans eA, eB'.trans eB⟩,
    ⟨he, dA', dB'⟩, hcolor, ?_⟩
  rw [show z - Z = bd p from sub_sub_cancel ..]
  exact ⟨p, hp, rfl⟩

/-- Sufficiently many possible first-map images permit a replacement
without changing the original homology class or any of the equations.
The scalar may vanish. -/
theorem reduce (_hd : 1 ≤ d) (hj : Function.Injective J) (hi : Set.Infinite (Set.range L))
    (ht : Witness d L J c z a b) :
    ∃ z' a' b', Witness d L J c z' a' b' ∧ Clean d L z' a' b' ∧ z - z' ∈ Boundary G d := by
  have hf : Fresh.Ample L := by
    intro S
    obtain ⟨_, ⟨g, rfl⟩, h⟩ := hi.exists_notMem_finset S
    exact ⟨g,h⟩
  have hcfg : Fresh.Config (id ∘ L) :=
    ⟨hf, fun a => ⟨fun y => y * L a, fun _ _ => mul_right_cancel, fun x => map_mul L x a⟩⟩
  obtain ⟨z', a', b', ht', he, _, h⟩ := colored id hj hcfg ht
  exact ⟨z', a', b', ht', he, h⟩

theorem infinite_range [Infinite G] (L : G →* H) [Finite L.ker] :
    Set.Infinite (Set.range L) := by
  intro h
  have hh : Finite L.range := h.to_subtype
  have : Finite G := L.finite_iff_finite_ker_range.mpr ⟨inferInstance, hh⟩
  exact not_finite G

theorem wedge_infinite (F : Type) [Field F] [Infinite F] {r : ℕ} (hr : 3 ≤ r) :
    Set.Infinite (Set.range ((PolyRep.wedge r).gl F)) := by
  let i : Fin r := ⟨0, by omega⟩
  have hi : Function.Injective (Torus.line F {i}) := by
    intro x y he
    have h := congrArg (fun M : SquareGL F r => M.val i i) he
    apply Units.ext
    simpa only [Torus.entry, Finset.mem_singleton, ite_true] using h
  have : Infinite Fˣ := by
    refine ⟨fun h => ?_⟩
    apply Set.infinite_univ (α := F)
    apply ((Set.finite_range (fun x : Fˣ => (x : F))).insert (0 : F)).subset
    intro x _
    by_cases hx : x = 0
    · exact .inl hx
    · exact .inr ⟨Units.mk0 x hx, rfl⟩
  let _ := Infinite.of_injective _ hi
  obtain ⟨fin, _⟩ := WedgeKernel.small F r hr
  exact infinite_range _

#print axioms mono
#print axioms colored
#print axioms reduce
#print axioms infinite_range
#print axioms wedge_infinite

end WeightProof.FreshCircuits

import OneTarget
import PolarSpecial

/-!
Find the least rank with nonzero weight detection on ordinary homology.
Lifting determinants enables the use of determinant-one matrices.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.OneCycle

open WeightProof.Polar WeightProof.Cone

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open Matrix WeightProof.Fibre

variable {w : ℕ}

def Seen (F : Type) [Field F] (d w n : ℕ) : Prop :=
  ∃ x : Level F d n, detect w (MonoidHom.id _) x ≠ 0

def First (F : Type) [Field F] (d w n : ℕ) : Prop :=
  ∀ k, k < n → ¬ Seen F d w k

theorem seen_rep {f : G →* Single F n} {x : Hom G d}
    (h : detect w f x ≠ 0) : Seen F d w n := by
  refine ⟨fwd d f x,?_⟩
  rwa [detect_comp,MonoidHom.id_comp]

theorem seen_iff (hd : 0 < d) :
    ¬ Vanishes F w d ↔ ∃ n, Seen F d w n := by
  rw [vanishes_iff hd]
  constructor
  · intro hn
    obtain ⟨n,hn⟩ := not_forall.mp hn
    obtain ⟨x,hx⟩ := not_forall.mp hn
    exact ⟨n,cl d x,fun h => hx ((target_iff hd _ _).mpr h)⟩
  rintro ⟨n,x,hx⟩ h
  obtain ⟨z,rfl⟩ := cl_surj d x
  exact hx ((target_iff hd _ _).mp (h n z))

theorem first_independent (hd : 0 < d) (hs : NoSplit F d w) (hm : First F d w n)
    {f : G →* Single F n} {x : Hom G d} (hn : detect w f x ≠ 0) : Independent f := by
  intro I inst φ hc hb
  obtain ⟨y,hy⟩ := cover_surj hc d x
  apply hn
  rw [← hy,detect_comp]
  refine built_mem (S := ⊥) hd hs y ?_ hb
  intro k hk g
  exact show detect w g y = 0 from Classical.byContradiction
    (fun h => hm _ hk (seen_rep h))

abbrev SGroup (F : Type) [Field F] (n : ℕ) : Subgroup (Single F n) :=
  (GeneralLinearGroup.det : Single F n →* Fˣ).ker

theorem special_subtype (F : Type) [Field F] (n : ℕ) :
    Special (SGroup F n).subtype := fun a => a.property

theorem special_seen [IsAlgClosed F] (hd : 0 < d) (hw : 1 < w)
    (hs : NoSplit F d w) (hn : Seen F d w n) :
    w ≤ n ∧ ∃ x : Hom (SGroup F n) d, detect w (SGroup F n).subtype x ≠ 0 := by
  obtain ⟨x,hx⟩ := hn
  have hw' : w ≤ n := le_of_not_gt fun h => hx (low_rank hd hs h _ _)
  obtain ⟨H,inst,φ,_,y,g,_,hg,he⟩ :=
    special_lift hd hw hs (by omega : 0 < n) (MonoidHom.id _) x
  let f : H →* SGroup F n := g.codRestrict _ hg
  refine ⟨hw',fwd d f y,?_⟩
  rw [detect_comp]
  change detect w g y ≠ 0
  rwa [he]

theorem first_seen [IsAlgClosed F] (hd : 0 < d) (hw : 1 < w)
    (hs : NoSplit F d w) (hn : ¬ Vanishes F w d) :
    ∃ n, w ≤ n ∧ First F d w n ∧
      ∃ x : Hom (SGroup F n) d, detect w (SGroup F n).subtype x ≠ 0 := by
  have h := (seen_iff hd).mp hn
  obtain ⟨hn',hx⟩ := special_seen hd hw hs (Nat.find_spec h)
  exact ⟨Nat.find h,hn',fun _ hk => Nat.find_min h hk,hx⟩

#print axioms seen_rep
#print axioms seen_iff
#print axioms first_independent
#print axioms special_subtype
#print axioms special_seen
#print axioms first_seen

end WeightProof.OneCycle

import PlaneLevi

/-!
Removing the shear inside a pair stabilizer and inside each subgroup that imposes a condition on its last two eigenvalues.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

variable {A C X Y Z : Mark F} {L J : List (Mark F)} {g t : Single F 3}

open WeightProof.Shear

variable {K D : Subgroup (Single F 3)}

theorem inside_upper (h : K ≤ pairGroup F) : Flag.Upper Fin.val K.subtype := by
  intro a i j hij
  obtain ⟨hl,hr⟩ := (pair_iff _).mp (h a.prop)
  change a.val.val i j = 0
  fin_cases i
  · exact False.elim (Nat.not_lt_zero _ hij)
  · exact hr j (ne_of_gt (show j < (1 : Fin 3) from hij))
  exact hl j (ne_of_gt (show j < (2 : Fin 3) from hij))

theorem inside_erase (h : K ≤ pairGroup F) (a : K) :
    let b := eraseRep (Flag.cut_preserves (inside_upper h) 1) a
    b ∈ diagGroup F ∧ b.val 1 1 = a.val.val 1 1 ∧ b.val 2 2 = a.val.val 2 2 := by
  refine ⟨(diag_iff _).mpr ?_,Flag.erased (inside_upper h) 1 a 1 1,
    Flag.erased (inside_upper h) 1 a 2 2⟩
  intro i j hij
  rw [Flag.erased (inside_upper h) 1]
  obtain ⟨hl,hr⟩ := (pair_iff _).mp (h a.prop)
  fin_cases i
  · fin_cases j <;> first | contradiction | rfl
  · exact hr j hij
  exact hl j hij

theorem diag_retract (F : Type) [Field F] : Retracts (diagGroup F) (pairGroup F) := by
  have hh : pairGroup F ≤ pairGroup F := le_rfl
  refine internal_retract (Flag.cut_preserves (inside_upper hh) 1)
    (diag_pair F) (fun a => (inside_erase hh a).1) ?_
  intro z hz
  ext i j
  rw [Flag.cut_left,Flag.cut_right]
  by_cases h : i = j
  · rw [h]
  rw [(diag_iff _).mp hz i j h]
  simp

theorem inside_carries (h : K ≤ pairGroup F) (hle : D ≤ K)
    (he : ∀ a : K, ∀ b ∈ diagGroup F, b.val 1 1 = a.val.val 1 1 →
      b.val 2 2 = a.val.val 2 2 → b ∈ D)
    (hm : ∀ b ∈ diagGroup F, b.val 1 1 = b.val 2 2 → b ∈ K) (q : ℕ) :
    Carries K D q := by
  refine internal_carries F (Flag.cut_preserves (inside_upper h) 1)
    (Flag.cut_sq _ _ _) hle ?_ ?_ q
  · intro a
    obtain ⟨hd,h1,h2⟩ := inside_erase h a
    exact he a _ hd h1 h2
  intro b hb
  refine hm b ((diag_iff _).mpr ?_) ?_
  · intro i j hne
    rw [hb]
    simp [Flag.cut,one_apply,hne]
  rw [hb]
  simp [Flag.cut]

theorem pair_carries (F : Type) [Field F] (q : ℕ) :
    Carries (pairGroup F) (diagGroup F) q :=
  inside_carries le_rfl (diag_pair F) (fun _ _ h _ _ => h) (fun _ h _ => diag_pair _ h) q

#print axioms inside_upper
#print axioms inside_erase
#print axioms diag_retract
#print axioms inside_carries
#print axioms pair_carries

end WeightProof.Plane

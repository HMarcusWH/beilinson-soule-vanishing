import Residue
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
Algebraic closedness of the ultraproduct. Lift a monic irreducible
polynomial and keep the index of its leading coefficient fixed. This
coefficient is one on a large set of coordinates, so roots can be
chosen there without controlling the degree elsewhere.
-/

set_option autoImplicit false

open Filter Polynomial

namespace WeightProof.Closed

theorem closed (E : ℕ → Type) [∀ i, Field (E i)] [∀ i, IsAlgClosed (E i)]
    (U : Ultrafilter ℕ) : IsAlgClosed (Residue.K E U) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  obtain ⟨q, hq⟩ := Polynomial.map_surjective _ (Residue.surjective E U) p
  have hn : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have he : ∀ᶠ i in (U : Filter ℕ), q.coeff p.natDegree i = 1 := by
    apply (Residue.eq_iff E U (q.coeff p.natDegree) 1).mp
    rw [← coeff_map, hq, hm.coeff_natDegree, map_one]
  let f (i : ℕ) := q.map (Pi.evalRingHom E i)
  let x (i : ℕ) := Classical.epsilon (f i).IsRoot
  refine ⟨Residue.φ E U x, ?_⟩
  rw [← hq, eval_map_apply, ← map_zero (Residue.φ E U), Residue.eq_iff]
  refine he.mono fun i hi => ?_
  have hne : (f i).coeff p.natDegree ≠ 0 := by
    change (q.map (Pi.evalRingHom E i)).coeff p.natDegree ≠ 0
    rw [coeff_map, Pi.evalRingHom_apply, hi]
    exact one_ne_zero
  have hd : 0 < (f i).degree :=
    natDegree_pos_iff_degree_pos.mp (hn.trans_le (le_natDegree_of_ne_zero hne))
  have hr : (f i).IsRoot (x i) := Classical.epsilon_spec (IsAlgClosed.exists_root _ hd.ne')
  change (Pi.evalRingHom E i) (q.eval x) = 0
  rw [← eval_map_apply]
  exact hr

#print axioms closed

end WeightProof.Closed

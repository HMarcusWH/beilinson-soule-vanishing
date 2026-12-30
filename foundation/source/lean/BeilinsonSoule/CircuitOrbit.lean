module

public import BeilinsonSoule.CircuitChains
public import BeilinsonSoule.BarAverage

/-!
Coinvariants of the finite triangle calculation. The action may carry
signs and may have arbitrary stabilizers. The input action need only
preserve the edge support bound and commute with incidence. Exactness
at signed edge orbits does not identify all lifts of a cubic four-face
term with circuits.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Circuit.Chains

open Finset

abbrev X := C ℚ
abbrev EndX := X →ₗ[ℚ] X

variable {H : Type*} [Group H] [Fintype H]

structure Action (H : Type*) [Group H] where
  vertex : H → EndX
  edge : H → EndX
  comp : ∀ g h t, vertex g (vertex h t) = vertex (g*h) t
  over : ∀ g u, Over u → Over (edge g u)
  chain : ∀ g u, d₁ ℚ (edge g u) = vertex g (d₁ ℚ u)

/-- The subspace defining the coinvariants of any linear family. -/
def relations (A : H → EndX) : Submodule ℚ X :=
  Submodule.span ℚ {v | ∃ g t, v = A g t - t}

def avg (A : H → EndX) : EndX :=
  Bar.av Finset.univ A

omit [Group H] in
theorem avg_eval (A : H → EndX) (v : X) :
    avg A v = Bar.av univ (fun g => A g v) := by
  simp [avg, Bar.av, LinearMap.sum_apply]

theorem avg_over (D : Action H) (u : X) (hu : Over u) : Over (avg D.edge u) := by
  intro i hi
  by_contra hn
  have h : ∀ g, D.edge g u i = 0 := by
    intro g
    by_contra h
    exact hn (D.over g u hu _ (Finsupp.mem_support_iff.mpr h))
  apply Finsupp.mem_support_iff.mp hi
  rw [avg_eval]
  simp [Bar.av, h]

theorem kills (D : Action H) : relations D.vertex ≤ LinearMap.ker (avg D.vertex) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨g, t, rfl⟩
  change avg D.vertex (D.vertex g t - t) = 0
  rw [map_sub, sub_eq_zero, avg_eval, avg_eval]
  simp only [D.comp]
  exact Bar.av_permute (e := fun h => h*g) (fun _ _ => mem_univ _)
    (fun _ _ _ _ => mul_right_cancel) (fun h => D.vertex h t)

theorem same (A : H → EndX) (u : X) : avg A u - u ∈ relations A := by
  have h : ∀ g, A g u - u ∈ relations A :=
    fun g => Submodule.subset_span (by exact ⟨g, u, rfl⟩)
  rw [avg_eval]
  have e : Bar.av univ (fun g => A g u - u) = Bar.av univ (fun g => A g u) - u := by
    rw [Bar.av_sub, Bar.av_const univ_nonempty]
  rw [← e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun g _ => h g))

/-- A projected cycle need not itself have zero incidence. -/
theorem fill_orbit (D : Action H) (u : X) (hu : Over u)
    (hc : d₁ ℚ u ∈ relations D.vertex) :
    ∃ v, d₂ ℚ v - u ∈ relations D.edge := by
  have h : d₁ ℚ (avg D.edge u) = 0 := by
    rw [avg_eval, Bar.av_map]
    simp only [D.chain]
    rw [← avg_eval]
    exact LinearMap.mem_ker.mp (kills D hc)
  obtain ⟨v, hv⟩ := fill _ (avg_over D u hu) h
  exact ⟨v, by rw [hv]; exact same D.edge u⟩

end BeilinsonSoule.Circuit.Chains

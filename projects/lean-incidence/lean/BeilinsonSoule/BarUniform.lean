module

public import BeilinsonSoule.BarPatterns

/-!
A uniform primitive length in the fourth-power range. The theorem quantifies
over all discrete groups in each universe and all rational coefficients.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset

universe u

variable {N L m : ℕ}

def row (N i : ℕ) := (List.range N).map (fun j => (i,j))

def rows (m N : ℕ) := (range m).image (row N)

def alphabet (m N : ℕ) := range m ×ˢ range N

theorem row_length (N i : ℕ) : (row N i).length = N := by simp [row]

theorem row_letters : ∀ w ∈ rows m N, WithLetters (alphabet m N) w := by
  intro w hw x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact mem_product.mpr ⟨hi,mem_range.mpr (List.mem_range.mp hj)⟩

theorem row_templates (p : 0 < L) (small : m < 2 ^ L) (sizeN : 96*L^4 ≤ N) :
    ∃ B, ∀ a : Realization.{u,0} (ℕ × ℕ), Supplies N B (rows m N) a := by
  refine templates (alphabet m N) _ p row_letters ?_ ?_ sizeN
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact row_length _ _
  · exact card_image_le.trans_lt (by rwa [card_range])

variable {G : Type u} [Group G]

omit [Group G] in
theorem number (s : Finset (List G)) :
    ∃ (i : List G → ℕ) (v : ℕ → List G), ∀ w ∈ s, i w < s.card ∧ v (i w) = w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => [], by simp⟩
  | @insert w s hw ih =>
    obtain ⟨i,v,h⟩ := ih
    refine ⟨fun u => if u = w then s.card else i u, fun j => if j = s.card then w else v j, ?_⟩
    intro u hu
    rw [card_insert_of_notMem hw]
    dsimp only
    rcases mem_insert.mp hu with rfl | m
    · simp
    · have ne : u ≠ w := fun e => hw (e ▸ m)
      obtain ⟨low,eq⟩ := h u m
      rw [ite_eq_right ne, ite_eq_right low.ne]
      exact ⟨by omega, eq⟩

def read (v : ℕ → List G) (x : ℕ × ℕ) := ((v x.1)[x.2]?).getD 1

theorem read_row {v : ℕ → List G} {w : List G} {i : ℕ} (e : v i = w) (l : w.length = N) :
    (row N i).map (read v) = w := by
  apply List.ext_getElem
  · rw [List.length_map, row_length, l]
  · intro j h q
    simp [row, read, e, List.getElem?_eq_getElem q]

/-- Every cycle carried on t is the image of a formal coefficient chain on
the disjoint templates. The map on letters is chosen once for the whole family. -/
theorem encode (t : Finset (List G)) (size : t.card ≤ m) (len : ∀ w ∈ t, w.length = N) :
    ∃ a : ℕ × ℕ → G, ∀ z : Chain G, z.support ⊆ t →
      ∃ u : Chain (ℕ × ℕ), u.support ⊆ rows m N ∧ push a u = z := by
  obtain ⟨i,v,h⟩ := number t
  let echo := extend (fun w => b (row N (i w)))
  refine ⟨read v, ?_⟩
  intro z sub
  have o : Over (fun w => w ∈ t) z := fun _ e => sub e
  refine ⟨echo z, ?_, ?_⟩
  · have e : Over (fun w => w ∈ rows m N) (echo z) := by
      refine o.bind echo ?_
      intro w hw
      unfold echo
      rw [eval]
      exact over_b (mem_image.mpr ⟨i w,mem_range.mpr ((h w hw).1.trans_le size),rfl⟩)
    exact fun _ hx => e _ hx
  · refine o.ext ((push (read v)).comp echo) LinearMap.id ?_
    intro w hw
    unfold echo
    rw [LinearMap.comp_apply, eval, push_b, read_row (h w hw).2 (len w hw), LinearMap.id_apply]

theorem uniform_common (p : 0 < L) (small : m < 2 ^ L) (sizeN : 96*L^4 ≤ N) :
    ∃ B, ∀ {H : Type u} [Group H] (t : Finset (List H)), t.card ≤ m →
      (∀ w ∈ t, w.length = N) → ∃ A, A.card ≤ B ∧ Common N t A := by
  obtain ⟨B,h⟩ := row_templates.{u} p small sizeN
  refine ⟨B, ?_⟩
  intro H _ t size len
  obtain ⟨a, pre⟩ := encode t size len
  obtain ⟨A, bound, lift⟩ := h ⟨H, inferInstance, a⟩
  refine ⟨A, bound, fun z sub cy => ?_⟩
  obtain ⟨u, sup, rfl⟩ := pre z sub
  exact lift u sup cy

/-- The same B works for every group and every cycle of the specified size.
N is the length of a homogeneous word, so the bar degree is N - 1. -/
theorem uniform (p : 0 < L) (small : m < 2 ^ L) (sizeN : 96*L^4 ≤ N) :
    ∃ B, ∀ {H : Type u} [Group H] (z : Chain H), Cycle N z → z.support.card ≤ m →
      ∃ h : Chain H, h.support.card ≤ B ∧ Solves N z h := by
  obtain ⟨B, all⟩ := uniform_common.{u} p small sizeN
  refine ⟨B, ?_⟩
  intro H _ z cy size
  obtain ⟨A,bound,cov⟩ := all z.support size cy.1
  obtain ⟨h,sub,sol⟩ := cov z Subset.rfl cy
  exact ⟨h,(card_le_card sub).trans bound,sol⟩

end BeilinsonSoule.Bar

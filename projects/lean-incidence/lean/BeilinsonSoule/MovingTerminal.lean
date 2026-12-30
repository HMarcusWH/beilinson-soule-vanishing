module

public import BeilinsonSoule.MovingGenerators

/-!
Arbitrary alternating terminal cycles need only be closed modulo
alternation. The correction at a single fixed point produces a strictly
closed lift. No compatibility of that point with group elements is assumed.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

variable {X G : Type*}

def flip3 : Fin 2 → Three X → Three X
  | 0, (a,b,c) => (b,a,c)
  | 1, (a,b,c) => (a,c,b)

def alt3 (X : Type*) : Submodule ℚ (Free (Three X)) :=
  Submodule.span ℚ {v | ∃ i x, atom (flip3 i x) + atom x = v}

theorem alt_head (u : X) {c : Free (Three X)} (h : c ∈ alt3 X) :
    push (prepend4 u) c ∈ alt4 X := by
  suffices hh : alt3 X ≤ (alt4 X).comap (push (prepend4 u)) from hh h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,x,rfl⟩
  have e : prepend4 u (flip3 i x) = flip4 i.succ (prepend4 u x) := by
    rcases x with ⟨a,b,c⟩
    fin_cases i <;> rfl
  change push (prepend4 u) (atom (flip3 i x) + atom x) ∈ alt4 X
  rw [map_add,push_atom,push_atom,e]
  exact alt4_mem _ _

theorem correct_frame (p : X) {c : Free (Four X)} (hc : D4 c ∈ alt3 X) :
    c - D5 (push (prepend5 p) c) ∈ alt4 X := by
  have e := cone4 p c
  rw [← eq_sub_iff_add_eq] at e
  rw [e,sub_sub_cancel]
  exact alt_head p hc

variable [Group G] [MulAction G X]

omit [MulAction G X] in
theorem change_frame (p : X) {c : Free (Four X)} (hc : D4 c ∈ alt3 X)
    (S : Submodule ℚ (Free (Five (Alphabet G X)))) (a : alt5 (Alphabet G X) ≤ S) :
    packet (1:G) c ∈ S ↔ packet (1:G) (D5 (push (prepend5 p) c)) ∈ S := by
  have f : packet (1:G) (c - D5 (push (prepend5 p) c)) ∈ S :=
    a (alt_tail (first 1) (alt4_image inc (correct_frame p hc)))
  rw [map_sub] at f
  constructor
  · intro h
    simpa only [sub_sub_cancel] using S.sub_mem h f
  · intro h
    simpa only [sub_add_cancel] using S.add_mem f h

theorem terminal_generators (p : X) {U : Set G} (gen : Subgroup.closure U = ⊤)
    {c : Free (Four X)} (hc : D4 c ∈ alt3 X) :
    packet (1:G) c ∈ allAlt G X ↔ packet (1:G) c ∈ generatedMenu U X := by
  rw [change_frame p hc (allAlt G X) le_sup_right,
      change_frame p hc (generatedMenu U X) (le_sup_right.trans le_sup_left)]
  exact generators_iff p gen (D4_D5 _)

theorem terminal_fixed (p : X) {c : Free (Four X)} (hc : D4 c ∈ alt3 X) :
    packet (1:G) c ∈ allAlt G X ↔
      ∃ r ∈ identified G X, ∃ y, r + D6 y = push (prepend5 p) c := by
  rw [change_frame p hc (allAlt G X) le_sup_right,fixed_iff_two p]
  exact two_alt p (D4_D5 _)

theorem terminal_universal (p : X) (T : Submodule ℚ (Free (Four X))) (a : alt4 X ≤ T)
    {U : Set G} (gen : Subgroup.closure U = ⊤) :
    (∀ z, D5 z ∈ T → ∃ r ∈ identified G X, ∃ y, r + D6 y = z) ↔
      ∀ c ∈ T, D4 c ∈ alt3 X → packet (1:G) c ∈ generatedMenu U X := by
  constructor
  · intro h c hc eq
    rw [← terminal_generators p gen eq,terminal_fixed p eq]
    apply h
    simpa only [sub_sub_cancel] using T.sub_mem hc (a (correct_frame p eq))
  · intro h z hz
    rw [fixed_iff_two p]
    exact menu_le (h _ hz (by rw [D4_D5]; exact Submodule.zero_mem _))

end BeilinsonSoule.Moving

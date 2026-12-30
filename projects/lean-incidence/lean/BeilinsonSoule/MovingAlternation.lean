module

public import BeilinsonSoule.MovingLabels

/-!
Adjacent interchanges generate all alternating relations. These
relations are added on both sides of the two-letter theorem.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

variable {X Y : Type*}

def flip4 : Fin 3 → Four X → Four X
  | 0, (a,b,c,d) => (b,a,c,d)
  | 1, (a,b,c,d) => (a,c,b,d)
  | 2, (a,b,c,d) => (a,b,d,c)

def alt4 (X : Type*) : Submodule ℚ (Free (Four X)) :=
  Submodule.span ℚ {v | ∃ i x, atom (flip4 i x) + atom x = v}

theorem alt4_mem (i : Fin 3) (x : Four X) :
    atom (flip4 i x) + atom x ∈ alt4 X := Submodule.subset_span ⟨i,x,rfl⟩

theorem alt4_image (f : X → Y) {c : Free (Four X)} (h : c ∈ alt4 X) :
    push (map4 f) c ∈ alt4 Y := by
  suffices hh : alt4 X ≤ (alt4 Y).comap (push (map4 f)) from hh h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,x,rfl⟩
  have e : map4 f (flip4 i x) = flip4 i (map4 f x) := by
    rcases x with ⟨a,b,c,d⟩
    fin_cases i <;> rfl
  change push (map4 f) (atom (flip4 i x) + atom x) ∈ alt4 Y
  rw [map_add,push_atom,push_atom,e]
  exact alt4_mem _ _

def flip5 : Fin 4 → Five X → Five X
  | 0, ((a,b,c,d),e) => ((b,a,c,d),e)
  | 1, ((a,b,c,d),e) => ((a,c,b,d),e)
  | 2, ((a,b,c,d),e) => ((a,b,d,c),e)
  | 3, ((a,b,c,d),e) => ((a,b,c,e),d)

def alt5 (X : Type*) : Submodule ℚ (Free (Five X)) :=
  Submodule.span ℚ {v | ∃ i x, atom (flip5 i x) + atom x = v}

theorem alt5_mem (i : Fin 4) (x : Five X) :
    atom (flip5 i x) + atom x ∈ alt5 X := Submodule.subset_span ⟨i,x,rfl⟩

theorem alt5_image (f : X → Y) {c : Free (Five X)} (h : c ∈ alt5 X) :
    push (map5 f) c ∈ alt5 Y := by
  suffices hh : alt5 X ≤ (alt5 Y).comap (push (map5 f)) from hh h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,x,rfl⟩
  have e : map5 f (flip5 i x) = flip5 i (map5 f x) := by
    rcases x with ⟨⟨a,b,c,d⟩,s⟩
    fin_cases i <;> rfl
  change push (map5 f) (atom (flip5 i x) + atom x) ∈ alt5 Y
  rw [map_add,push_atom,push_atom,e]
  exact alt5_mem _ _

theorem alt_tail (u : X) {c : Free (Four X)} (h : c ∈ alt4 X) :
    push (tail5 u) c ∈ alt5 X := by
  suffices hh : alt4 X ≤ (alt5 X).comap (push (tail5 u)) from hh h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,x,rfl⟩
  have e : tail5 u (flip4 i x) = flip5 i.castSucc (tail5 u x) := by
    rcases x with ⟨a,b,c,d⟩
    fin_cases i <;> rfl
  change push (tail5 u) (atom (flip4 i x) + atom x) ∈ alt5 X
  rw [map_add,push_atom,push_atom,e]
  exact alt5_mem _ _

theorem alt_boundary {c : Free (Five X)} (h : c ∈ alt5 X) : D5 c ∈ alt4 X := by
  suffices hh : alt5 X ≤ (alt4 X).comap D5 from hh h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,⟨⟨a,b,c,d⟩,e⟩,rfl⟩
  change D5 (atom (flip5 i ((a,b,c,d),e)) + atom ((a,b,c,d),e)) ∈ alt4 X
  fin_cases i
  · have m := (alt4 X).add_mem (alt4_mem 0 (a,b,d,e))
      ((alt4 X).add_mem (Submodule.neg_mem _ (alt4_mem 0 (a,b,c,e)))
        (alt4_mem 0 (a,b,c,d)))
    convert m using 1
    simp [D5,flip5,flip4,d5]
    abel
  · have m := (alt4 X).add_mem (alt4_mem 0 (b,c,d,e))
      ((alt4 X).add_mem (Submodule.neg_mem _ (alt4_mem 1 (a,b,c,e)))
        (alt4_mem 1 (a,b,c,d)))
    convert m using 1
    simp [D5,flip5,flip4,d5]
    abel
  · have m := (alt4 X).add_mem (alt4_mem 1 (b,c,d,e))
      ((alt4 X).add_mem (Submodule.neg_mem _ (alt4_mem 1 (a,c,d,e)))
        (alt4_mem 2 (a,b,c,d)))
    convert m using 1
    simp [D5,flip5,flip4,d5]
    abel
  · have m := (alt4 X).add_mem (alt4_mem 2 (b,c,d,e))
      ((alt4 X).add_mem (Submodule.neg_mem _ (alt4_mem 2 (a,c,d,e)))
        (alt4_mem 2 (a,b,d,e)))
    convert m using 1
    simp [D5,flip5,flip4,d5]
    abel

end BeilinsonSoule.Moving

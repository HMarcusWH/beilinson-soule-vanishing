module

public import BeilinsonSoule.Cube
public import Mathlib.Algebra.Field.Rat

/-!
The two markings retained on each ordered quartet have coefficients in
a common signed orientation. The outer deletion sign is absorbed into
each coefficient. `regular` compares the two occurrences of a retained
triple of pairs. `privateRow` reads one of the four rows unique to the
alternative marking. The finite arithmetic replay checks these incidences
for the concrete fibers. This file proves the resulting identities.
-/

@[expose] public section

namespace BeilinsonSoule.Marked

open Cube

variable {ι : Type*} [DecidableEq ι]

abbrev Coeff (ι : Type*) := Finset ι → ι → ℚ

/-- Two arrays, in order the original and the alternative marks. -/
abbrev Chain (ι : Type*) := Coeff ι × Coeff ι

def forget (z : Chain ι) (t : Finset ι) (i : ι) := z.1 t i + z.2 t i

def B (z : Chain ι) (t : Finset ι) (i j : ι) := forget z t i - forget z t j

def regular (z : Chain ι) (s : Finset ι) (i j : ι) :=
  z.1 (flip s i) i - z.1 (flip s j) j

def privateRow (z : Chain ι) (t : Finset ι) (i : ι) := z.2 t i

def sharp (w : Finset ι → ℚ) : Chain ι := (fun t i => w (flip t i), 0)

def change (c : Coeff ι) : Chain ι := (c, -c)

def vertical (v : Finset ι → ℚ) : Chain ι := (fun t _ => v t, 0)

def correction (c : Coeff ι) (v : Finset ι → ℚ) : Chain ι := change c + vertical v

omit [DecidableEq ι] in
theorem B_add (z y : Chain ι) (t : Finset ι) (i j : ι) :
    B (z + y) t i j = B z t i j + B y t i j := by
  simp only [B, forget, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  abel

omit [DecidableEq ι] in
theorem B_correction (c : Coeff ι) (v : Finset ι → ℚ) (t : Finset ι) (i j : ι) :
    B (correction c v) t i j = 0 := by
  simp [correction, change, vertical, B, forget]


theorem B_sharp (w : Finset ι → ℚ) (t : Finset ι) (i j : ι) :
    B (sharp w) t i j = boundary w t i j := by
  simp [sharp, B, forget, boundary]

theorem d_sharp (w : Finset ι → ℚ) (s : Finset ι) (i j : ι) :
    regular (sharp w) s i j = 0 ∧ privateRow (sharp w) s i = 0 := by
  simp [regular, privateRow, sharp]

/-- Every retained component contributes a common coefficient. -/
theorem sharp_exact (o : ι) (z : Chain ι)
    (reg : ∀ s i j, regular z s i j = 0)
    (alt : ∀ t i, privateRow z t i = 0) : ∃ w, z = sharp w := by
  refine ⟨fun s => z.1 (flip s o) o, Prod.ext ?_ ?_⟩
  · funext t i
    have e := sub_eq_zero.mp (reg (flip t i) i o)
    simpa [sharp] using e
  · funext t i
    exact alt t i

def singles (t : Finset ι) : ℚ := if t.card = 1 then 1 else 0
def atZero (s : Finset ι) : ℚ := if s = ∅ then 1 else 0
def cones (t : Finset ι) (i : ι) : ℚ := singles t - atZero (flip t i)
def f (ι : Type*) [DecidableEq ι] : Chain ι := (0, cones)
def withheld (t : Finset ι) : ℚ := 1 - singles t
def other (s : Finset ι) : ℚ := 1 - atZero s

/-- Both solutions in one identity. Taking 1 uses all other even masks,
and taking 0 restores the original filling with the prescribed minus sign. -/
theorem solution (a : ℚ) :
    f ι + correction cones (fun t => a - singles t) =
      sharp (fun s => a - atZero s) := by
  apply Prod.ext
  · funext t i
    simp [f, correction, change, vertical, cones, sharp]

  · funext t i
    simp [f, correction, change, vertical, sharp]

theorem control (t : Finset ι) (i j : ι) :
    B (f ι) t i j = -boundary atZero t i j ∧
    B (f ι) t i j = B (sharp other) t i j ∧
    f ι + correction cones withheld = sharp other := by
  have he := solution (ι := ι) 1
  have heq : B (f ι) t i j = B (sharp other) t i j := by
    change B (f ι) t i j = B (sharp (fun s => 1 - atZero s)) t i j
    rw [← he, B_add, B_correction, add_zero]
  refine ⟨?_, heq, he⟩
  rw [heq, B_sharp]
  unfold boundary other
  abel

/-- Signed sum of two ordinary and four private rows along
{0} -- {0,1} -- {0,1,2} -- {0,1,2,3} -- {0,1,2,3,4}. -/
def compareRows (z : Chain ι) (s : Finset ι) (i j : ι) : ℚ :=
  regular z s i j + privateRow z (flip s i) i - privateRow z (flip s j) j

def test (z : Chain (Fin 5)) : ℚ :=
  compareRows z {0,1} 1 2 + compareRows z {0,1,2,3} 3 4

theorem compare_forget (z : Chain ι) (s : Finset ι) (i j : ι) :
    compareRows z s i j = forget z (flip s i) i - forget z (flip s j) j := by
  unfold compareRows regular privateRow forget
  abel

theorem test_add (z y : Chain (Fin 5)) : test (z + y) = test z + test y := by
  simp only [test, compareRows, regular, privateRow, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  abel

theorem test_f : test (f (Fin 5)) = 1 := by
  rw [test, compare_forget, compare_forget]
  rw [show flip ({0,1} : Finset (Fin 5)) 1 = {0} by decide,
      show flip ({0,1} : Finset (Fin 5)) 2 = {0,1,2} by decide,
      show flip ({0,1,2,3} : Finset (Fin 5)) 3 = {0,1,2} by decide,
      show flip ({0,1,2,3} : Finset (Fin 5)) 4 = {0,1,2,3,4} by decide]
  simp +decide [forget, f, cones, singles, atZero]

theorem test_sharp (w : Finset (Fin 5) → ℚ) : test (sharp w) = 0 := by
  simp [test, compareRows, regular, privateRow, sharp]

theorem test_correction (c : Coeff (Fin 5)) (v : Finset (Fin 5) → ℚ) :
    test (correction c v) = v {0} - v {0,1,2,3,4} := by
  have h (t : Finset (Fin 5)) (i : Fin 5) : forget (correction c v) t i = v t := by
    simp [forget, correction, change, vertical]

  unfold test
  rw [compare_forget, compare_forget, h, h, h, h]
  rw [show flip ({0,1} : Finset (Fin 5)) 1 = {0} by decide,
      show flip ({0,1} : Finset (Fin 5)) 2 = {0,1,2} by decide,
      show flip ({0,1,2,3} : Finset (Fin 5)) 3 = {0,1,2} by decide,
      show flip ({0,1,2,3} : Finset (Fin 5)) 4 = {0,1,2,3,4} by decide]
  abel

/-- Separation only for the specified finite family. -/
theorem no_top (c : Coeff (Fin 5)) (v w : Finset (Fin 5) → ℚ)
    (a : v {0} = 0) (b : v {0,1,2,3,4} = 0) :
    f (Fin 5) + correction c v ≠ sharp w := by
  intro eq
  have h := congrArg test eq
  rw [test_add, test_correction, test_f, a, b, test_sharp] at h
  exact (by simp : (1 : ℚ) + (0 - 0) ≠ 0) h

/-- Only geometric rows are needed for the separation. -/
theorem no_top_rows (c : Coeff (Fin 5)) (v : Finset (Fin 5) → ℚ)
    (a : v {0} = 0) (b : v {0,1,2,3,4} = 0) :
    let z := f (Fin 5) + correction c v
    ¬ ((∀ s, ¬ odd s → ∀ i j, regular z s i j = 0) ∧
       (∀ t, odd t → ∀ i, privateRow z t i = 0)) := by
  intro z h
  have hc : ∀ s, ¬ odd s → ∀ i j, compareRows z s i j = 0 := by
    intro s he i j
    rw [compareRows, h.1 s he, h.2 (flip s i) ((odd_flip s i).mpr he),
        h.2 (flip s j) ((odd_flip s j).mpr he)]
    simp
  have hs : test z = 0 := by
    rw [test, hc _ (by decide), hc _ (by decide), add_zero]
  dsimp only [z] at hs
  rw [test_add, test_correction, test_f, a, b] at hs
  exact (by simp : (1 : ℚ) + (0 - 0) ≠ 0) hs

end BeilinsonSoule.Marked

#print axioms BeilinsonSoule.Marked.sharp_exact
#print axioms BeilinsonSoule.Marked.control
#print axioms BeilinsonSoule.Marked.no_top

#print axioms BeilinsonSoule.Marked.no_top_rows

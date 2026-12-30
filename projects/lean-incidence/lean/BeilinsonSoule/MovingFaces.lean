module

public import BeilinsonSoule.CoverDimension

/-!
Alternating face operators before any projective identifications. The
identities hold even in the free group on ordered words. Only the six-lists
used on the left of the routing formulas have to be available as columns.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

open Finset

abbrev Three (X : Type*) := X × X × X
abbrev Four (X : Type*) := X × X × X × X
abbrev Five (X : Type*) := Four X × X
abbrev Six (X : Type*) := Five X × X

variable {X V : Type*} [AddCommGroup V]

def d4 (f : Three X → V) : Four X → V
  | (a,b,c,d) => f (b,c,d) - f (a,c,d) + f (a,b,d) - f (a,b,c)

def d5 (f : Four X → V) : Five X → V
  | ((a,b,c,d),e) => f (b,c,d,e) - f (a,c,d,e) + f (a,b,d,e) -
      f (a,b,c,e) + f (a,b,c,d)

def d6 (f : Five X → V) : Six X → V
  | (((a,b,c,d),e),g) => f ((b,c,d,e),g) - f ((a,c,d,e),g) +
      f ((a,b,d,e),g) - f ((a,b,c,e),g) + f ((a,b,c,d),g) - f ((a,b,c,d),e)

theorem dd4 (f : Three X → V) (x : Five X) : d5 (d4 f) x = 0 := by
  rcases x with ⟨⟨a,b,c,d⟩,e⟩
  simp only [d5,d4]
  abel

theorem dd5 (f : Four X → V) (y : Six X) : d6 (d5 f) y = 0 := by
  rcases y with ⟨⟨⟨a,b,c,d⟩,e⟩,g⟩
  simp only [d6,d5]
  abel

def prepend5 (p : X) : Four X → Five X
  | (a,b,c,d) => ((p,a,b,c),d)

def prepend6 (p : X) : Five X → Six X
  | ((a,b,c,d),e) => (((p,a,b,c),d),e)

theorem replaceOne (f : Five X → V) (p : X) (x : Five X) :
    f x = d6 f (prepend6 p x) + d5 (fun q => f (prepend5 p q)) x := by
  rcases x with ⟨⟨a,b,c,d⟩,e⟩
  simp only [prepend5,prepend6,d6,d5]
  abel

/-- All five alternatives give the same four-boundary as the original. -/
theorem replaceBoundary (f : Four X → V) (p : X) (x : Five X) :
    d5 f x = d5 (fun q => d5 f (prepend5 p q)) x := by
  simpa only [dd5,zero_add] using replaceOne (d5 f) p x

def mixed (f : Five X → V) (x : Five X) (u : X) :=
  d5 (fun q => f (q,u)) x

def relay (f : Five X → V) (x : Five X) (u v : X) :=
  d5 (fun q => d6 f ((q,u),v)) x

theorem appendTwo (f : Five X → V) (q : Four X) (u v : X) :
    d6 f ((q,u),v) =
      d4 (fun t => f ((t.1,t.2.1,t.2.2,u),v)) q + f (q,v) - f (q,u) := by
  rcases q with ⟨a,b,c,d⟩
  rfl

theorem appendOne (f : Five X → V) (x : Five X) (u : X) :
    d6 f (x,u) = mixed f x u - f x := by
  rcases x with ⟨⟨a,b,c,d⟩,e⟩
  rfl

theorem mixed_boundary (f : Four X → V) (x : Five X) (u : X) :
    mixed (d5 f) x u = d5 f x := by
  have h := dd5 f (x,u)
  rw [appendOne,sub_eq_zero] at h
  exact h

theorem bypass (f : Five X → V) (x : Five X) (u v : X) :
    relay f x u v = mixed f x v - mixed f x u := by
  rcases x with ⟨⟨a,b,c,d⟩,e⟩
  simp only [relay,mixed,d6,d5]
  abel

theorem common_variable (f : Five X → V) (u : X) (y : Six X) :
    d6 (fun x => mixed f x u) y = 0 :=
  dd5 (fun q => f (q,u)) y

variable {I : Type*} [Module ℚ V]

/-- A packet consists of a signed collection of closed four-boundaries,
each with its own moving letter. Both hubs must be fresh when used. -/
theorem two_hubs (f : Five X → V) (s : Finset I) (a : I → ℚ)
    (x : I → Five X) (u : I → X) (left : I → Prop) [DecidablePred left]
    (v w : X) (close : ∀ φ : Four X → V, ∑ i ∈ s, a i • d5 φ (x i) = 0) :
    -(∑ i ∈ s, a i • relay f (x i) (u i) (if left i then v else w)) -
      (∑ i ∈ s with left i, a i • relay f (x i) v w) =
        ∑ i ∈ s, a i • mixed f (x i) (u i) := by
  rw [sum_filter,← sum_neg_distrib,← sum_sub_distrib]
  have h (i : I) :
      -(a i • relay f (x i) (u i) (if left i then v else w)) -
        (if left i then a i • relay f (x i) v w else 0) =
      a i • mixed f (x i) (u i) - a i • mixed f (x i) w := by
    by_cases c : left i <;> simp only [c,ite_true,ite_false,bypass,smul_sub] <;> abel
  simp only [h,sum_sub_distrib]
  exact sub_eq_self.mpr (close (fun q => f (q,w)))

/-- A single auxiliary letter suffices without constraints on the spokes. -/
theorem one_hub (f : Five X → V) (s : Finset I) (a : I → ℚ)
    (x : I → Five X) (u : I → X) (v : X)
    (close : ∀ φ : Four X → V, ∑ i ∈ s, a i • d5 φ (x i) = 0) :
    -(∑ i ∈ s, a i • relay f (x i) (u i) v) =
      ∑ i ∈ s, a i • mixed f (x i) (u i) := by
  simp only [bypass,smul_sub,sum_sub_distrib,neg_sub]
  exact sub_eq_self.mpr (close (fun q => f (q,v)))

end BeilinsonSoule.Moving

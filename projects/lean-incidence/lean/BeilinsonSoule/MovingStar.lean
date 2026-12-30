module

public import BeilinsonSoule.MovingFaces

/-!
The projective star and the triangle over one admissible six-list.
Edges can be evaluated in any additive group. No assumption of injectivity
of the assignment of fields to words is needed.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

open Finset

variable {X J V W : Type*} [AddCommGroup V] [AddCommGroup W]

def star (edge : J → J → V →+ W) (P : Five X → J) (L : Four X → J)
    (s : Four X → V) (x : Five X) : W :=
  d5 (fun q => edge (P x) (L q) (s q)) x

def triangle (edge : J → J → V →+ W) (a b c : J) (v : V) :=
  edge b c v - edge a c v + edge a b v

def over (edge : J → J → V →+ W) (P : Five X → J) (L : Four X → J)
    (s : Four X → V) (H : J) (x : Five X) : W :=
  d5 (fun q => -triangle edge (P x) H (L q) (s q)) x

theorem over_eq (edge : J → J → V →+ W) (P : Five X → J) (L : Four X → J)
    (s : Four X → V) (H : J) (x : Five X) :
    over edge P L s H x =
      star edge P L s x - d5 (fun q => edge H (L q) (s q)) x -
        edge (P x) H (d5 s x) := by
  rcases x with ⟨⟨a,b,c,d⟩,e⟩
  simp only [over,triangle,star,d5,map_add,map_sub]
  abel

theorem star_error (edge : J → J → V →+ W) (P : Five X → J) (L : Four X → J)
    (s : Four X → V) (H : J) (y : Six X) :
    d6 (over edge P L s H) y = d6 (star edge P L s) y -
      d6 (fun x => edge (P x) H (d5 s x)) y := by
  have h := dd5 (fun q => edge H (L q) (s q)) y
  rcases y with ⟨⟨⟨a,b,c,d⟩,e⟩,g⟩
  simp only [d6,over_eq]
  simp only [d6] at h
  rw [← sub_eq_zero,← neg_zero,← h]
  abel

theorem six_star (edge : J → J → V →+ W) (P : Five X → J) (L : Four X → J)
    (s : Four X → V) (H : J) (y : Six X) (balance : ∀ x, d5 s x = 0) :
    d6 (over edge P L s H) y = d6 (star edge P L s) y := by
  rw [star_error]
  rcases y with ⟨⟨⟨a,b,c,d⟩,e⟩,g⟩
  simp only [d6,balance,map_zero,sub_zero,add_zero]

theorem star_boundary (vertex : J → V →+ W) (P : Five X → J) (L : Four X → J)
    (s : Four X → V) (x : Five X) :
    star (fun a b => vertex b - vertex a) P L s x =
      d5 (fun q => vertex (L q) (s q)) x - vertex (P x) (d5 s x) := by
  rcases x with ⟨⟨a,b,c,d⟩,e⟩
  simp only [star,d5,AddMonoidHom.sub_apply,map_add,map_sub]
  abel

theorem prism (e : J → J → V →+ W) (a b c d : J) (v : V) :
    triangle e a b d v - triangle e a c d v =
      e a b v + (e b d v - e a c v) - e c d v := by
  unfold triangle
  abel

theorem legs (e : J → J → V →+ W) (a b : J) (T : Three X → J)
    (s : Three X → V) (q : Four X) :
    d4 (fun t => triangle e a b (T t) (s t)) q =
      e a b (d4 s q) + d4 (fun t => e b (T t) (s t)) q -
        d4 (fun t => e a (T t) (s t)) q := by
  rcases q with ⟨i,j,k,l⟩
  simp only [triangle,d4,map_add,map_sub]
  abel

/-- The two prism triangles and four triangles at the base of one edge. -/
theorem six_triangles (e : J → J → V →+ W) (a b c d : J) (T : Three X → J)
    (s : Three X → V) (q : Four X) (v : V) (five_term : d4 s q = v) :
    triangle e a b d v - triangle e a c d v +
      d4 (fun t => triangle e c d (T t) (s t)) q =
      e a b v + (e b d v - e a c v) +
        (d4 (fun t => e d (T t) (s t)) q - d4 (fun t => e c (T t) (s t)) q) := by
  rw [prism,legs,five_term]
  abel

end BeilinsonSoule.Moving

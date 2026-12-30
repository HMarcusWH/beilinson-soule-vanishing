module

public import Research.FaceValue
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Relations


variable {S J A B C W Z Y : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [AddCommGroup W] [AddCommGroup Z] [AddCommGroup Y]

/-- Pull a closed vector of triples back to tetrahedra, then apply a
    functional invariant under each transport. Here an arbitrary coefficient
    system can replace the scalar augmentation. -/
theorem descent (d : A →+ B) (e : B →+ C)
    (DA : (J → A) →+ (S → A)) (DB : (J → B) →+ (S → B))
    (p : A →+ W) (M : (J → W) →+ (S → W))
    (comm : ∀ a i, d (DA a i)=DB (fun j => d (a j)) i)
    (equiv : ∀ a i, p (DA a i)=M (fun j => p (a j)) i)
    (fill : ∀ b, e b=0 → ∃ a, d a=b)
    (van : ∀ a, d a=0 → p a=0)
    (F : S → A) (T Q : J → B)
    (h : ∀ i, d (F i)=DB T i)
    (hd : ∀ j, e (T j)=e (Q j))
    (hQ : DB Q=0) :
    ∃ r, (fun i => p (F i)) = M r := by
  choose a ha using fun j => fill (T j-Q j) (by rw [map_sub,hd,sub_self])
  have ha' : (fun j => d (a j))=T-Q := funext ha
  refine ⟨fun j => p (a j),?_⟩
  funext i
  have he : d (F i-DA a i)=0 := by
    rw [map_sub,comm,ha',map_sub,hQ,sub_zero,h,sub_self]
  have hv := van _ he
  rw [map_sub,equiv] at hv
  exact sub_eq_zero.mp hv

theorem obstruct (d : A →+ B) (e : B →+ C)
    (DA : (J → A) →+ (S → A)) (DB : (J → B) →+ (S → B))
    (p : A →+ W) (M : (J → W) →+ (S → W))
    (comm : ∀ a i, d (DA a i)=DB (fun j => d (a j)) i)
    (equiv : ∀ a i, p (DA a i)=M (fun j => p (a j)) i)
    (fill : ∀ b, e b=0 → ∃ a, d a=b)
    (van : ∀ a, d a=0 → p a=0)
    (F : S → A) (T : J → B) (h : ∀ i, d (F i)=DB T i)
    (dual : (S → W) →+ Z) (hz : ∀ r, dual (M r)=0)
    (ne : dual (fun i => p (F i))≠0) :
    ¬ ∃ Q, (∀ j, e (T j)=e (Q j)) ∧ DB Q=0 := by
  rintro ⟨Q,hd,hQ⟩
  obtain ⟨r,hr⟩ := descent d e DA DB p M comm equiv fill van F T Q h hd hQ
  exact ne (by rw [hr,hz])

theorem detect (b : B →+ A) (d : A →+ C)
    (p : A →+ Y) (f : A)
    (fill : ∀ a, d a=0 → ∃ x, b x=a)
    (five : ∀ x, p (b x)=0) (hf : d f=0) : p f=0 := by
  obtain ⟨x,hx⟩ := fill _ hf
  rw [← hx,five]

theorem closed_equivalence
    (d : B →+ C) (D : (J → B) →+ (S → B)) (t : J → B) :
    (∃ q, (∀ j, d (t j)=d (q j)) ∧ D q=0) ↔
      (∃ v, (∀ j, d (v j)=0) ∧ D v=D t) := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact ⟨t-q,fun j => by rw [Pi.sub_apply,map_sub,hq,sub_self],
      by rw [map_sub,h,sub_zero]⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨t-v,fun j => by rw [Pi.sub_apply,map_sub,hv,sub_zero],
      by rw [map_sub,h,sub_self]⟩

theorem transform_row {ι : Type*}
    (p : A →+ B) (I : Finset ι) (G : ι → A →+ A)
    (φ : ι → B →+ B) (equiv : ∀ i a, p (G i a)=φ i (p a))
    (j : ι → J) (m : ι → ℤ) (a : J → A) :
    p (∑ i ∈ I, m i • G i (a (j i))) =
      ∑ i ∈ I, m i • φ i (p (a (j i))) := by
  simp only [map_sum,map_zsmul,equiv]

theorem unchanged (L : W →+ Z) (D : Y →+ W)
    (p : B →+ W)
    (h : ∀ y, L (D y)=0)
    (k : ∀ b, L (p b)=0)
    (t : W) (ht : L t ≠ 0) : ¬ ∃ y b, D y+p b=t := by
  rintro ⟨y,b,he⟩
  exact ht (by rw [← he,map_add,h,k,add_zero])

end BeilinsonSoule.Relations

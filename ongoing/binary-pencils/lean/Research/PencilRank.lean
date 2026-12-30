module

public import Research.PencilFinite
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace BeilinsonSoule.Pencils

open Module LinearMap Submodule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {K Q : Type*} [AddCommGroup K] [Module F K] [AddCommGroup Q] [Module F Q]
variable (H : V →ₗ[F] V) (L : K →ₗ[F] V) (D : V →ₗ[F] Q)


variable (a : F) (e : V ≃ₗ[F] V)

def response : K →ₗ[F] Q := D.comp (e.symm.toLinearMap.comp L)

theorem response_apply (k : K) : response L D e k = D (e.symm (L k)) := rfl

theorem solve_shift (he : e.toLinearMap = shift H a) (k : K) (w : V) :
    H w = L k + a • w ↔ w = e.symm (L k) := by
  rw [← sub_eq_iff_eq_add,← shift_apply,← he,LinearEquiv.coe_coe,
    LinearEquiv.eq_symm_apply]

theorem response_ker (ha : a ≠ 0) (he : e.toLinearMap = shift H a) (k : K) (u : V) :
    (k,u) ∈ ker (pencil H L D a) ↔
      k ∈ ker (response L D e) ∧ u = -e.symm (L k) := by
  have hh := pencil_ker H L D a ha k (-u)
  rw [neg_neg,solve_shift H L a e he,neg_eq_iff_eq_neg] at hh
  rw [hh]
  constructor
  · rintro ⟨rfl,h⟩
    rw [neg_neg] at h
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    rw [neg_neg]
    exact ⟨rfl,h⟩

def takeK : ker (pencil H L D a) →ₗ[F] K :=
  (LinearMap.fst F K V).comp (ker (pencil H L D a)).subtype

theorem takeK_eq (ha : a ≠ 0) (he : e.toLinearMap = shift H a) :
    range (takeK H L D a) = ker (response L D e) := by
  ext k
  constructor
  · rintro ⟨⟨⟨x,u⟩,h⟩,rfl⟩
    exact ((response_ker H L D a e ha he x u).mp h).1
  · intro h
    exact ⟨⟨(k,-e.symm (L k)),(response_ker H L D a e ha he _ _).mpr ⟨h,rfl⟩⟩,rfl⟩

theorem takeK_inj (ha : a ≠ 0) (he : e.toLinearMap = shift H a) :
    Function.Injective (takeK H L D a) := by
  rintro ⟨⟨k,u⟩,h⟩ ⟨⟨s,v⟩,g⟩ h'
  change k = s at h'
  subst s
  apply Subtype.ext
  exact Prod.ext rfl (((response_ker H L D a e ha he _ _).mp h).2.trans
    ((response_ker H L D a e ha he _ _).mp g).2.symm)

theorem response_nullity (ha : a ≠ 0) (he : e.toLinearMap = shift H a) :
    finrank F (ker (pencil H L D a)) = finrank F (ker (response L D e)) := by
  rw [← takeK_eq H L D a e ha he,finrank_range_of_inj (takeK_inj H L D a e ha he)]

theorem response_zero (ha : a ≠ 0) (he : e.toLinearMap = shift H a) :
    Covers H L D a ↔ response L D e = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro k
    obtain ⟨u,hu⟩ := h k
    exact mem_ker.mp (((response_ker H L D a e ha he k u).mp hu).1)
  · intro h k
    exact ⟨-e.symm (L k),(response_ker H L D a e ha he _ _).mpr
      ⟨mem_ker.mpr (by rw [h];rfl),rfl⟩⟩

variable [FiniteDimensional F V] [FiniteDimensional F K]

theorem rank_increment (ha : a ≠ 0) (he : e.toLinearMap = shift H a) :
    finrank F (range (pencil H L D a)) =
      finrank F V + finrank F (range (response L D e)) := by
  have h := (pencil H L D a).finrank_range_add_finrank_ker
  have g := (response L D e).finrank_range_add_finrank_ker
  rw [finrank_prod,response_nullity H L D a e ha he] at h
  omega

theorem sample_rank (ha : a ≠ 0) (he : e.toLinearMap = shift H a) :
    finrank F (range (pencil H L D a)) = finrank F V ↔ Covers H L D a := by
  rw [rank_increment H L D a e ha he,response_zero H L D a e ha he,Nat.add_eq_left,
    Submodule.finrank_eq_zero,LinearMap.range_eq_bot]

theorem finite_rank_test {ι : Type*} [Fintype ι] (u : ι → F)
    (hu : Function.Injective u) (hn : ∀ i, u i ≠ 0)
    (hsize : finrank F (ker D) < Fintype.card ι)
    (hi : ∀ i, Function.Injective (shift H (u i))) :
    Tested H L D ↔ ∀ i, finrank F (range (pencil H L D (u i))) = finrank F V := by
  rw [sample_test H L D u hu hn hsize hi]
  apply forall_congr'
  intro i
  let e' := LinearEquiv.ofBijective (shift H (u i))
    ⟨hi i,LinearMap.surjective_of_injective (hi i)⟩
  exact (sample_rank H L D _ e' (hn i) rfl).symm

end BeilinsonSoule.Pencils

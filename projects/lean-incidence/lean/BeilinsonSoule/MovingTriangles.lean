module

public import BeilinsonSoule.MovingSeams

/-!
The common lift at a fixed point and an involution. Adjacent-swap
relations are kept on both sides. The bottom condition is deletion
to oriented pairs, with no chosen representative for a triple.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

variable {X G : Type*}

def D3 : Free (Three X) →ₗ[ℚ] Free (X × X) :=
  extend fun (a,b,c) => atom (b,c) - atom (a,c) + atom (a,b)

def alt2 (X : Type*) : Submodule ℚ (Free (X × X)) :=
  Submodule.span ℚ {v | ∃ a b, atom (a,b) + atom (b,a) = v}

theorem alt2_mem (a b : X) : atom (a,b) + atom (b,a) ∈ alt2 X :=
  Submodule.subset_span ⟨a,b,rfl⟩

theorem alt3_mem (i : Fin 2) (x : Three X) : atom (flip3 i x) + atom x ∈ alt3 X :=
  Submodule.subset_span ⟨i,x,rfl⟩

theorem alt3_image {Y : Type*} (f : X → Y) {z : Free (Three X)} (h : z ∈ alt3 X) :
    push (map3 f) z ∈ alt3 Y := by
  suffices hh : alt3 X ≤ (alt3 Y).comap (push (map3 f)) from hh h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,x,rfl⟩
  have e : map3 f (flip3 i x) = flip3 i (map3 f x) := by
    rcases x with ⟨a,b,c⟩
    fin_cases i <;> rfl
  change push (map3 f) (atom (flip3 i x) + atom x) ∈ alt3 Y
  rw [map_add,push_atom,push_atom,e]
  exact alt3_mem _ _

theorem D3_D4 (w : Free (Four X)) : D3 (D4 w) = 0 := by
  have h : (D3.comp D4 : Free (Four X) →ₗ[ℚ] _) = 0 := by
    apply checkAtoms
    rintro ⟨a,b,c,d⟩
    simp [D3,D4,d4]
    abel
  exact DFunLike.congr_fun h w

theorem alt3_boundary {z : Free (Three X)} (h : z ∈ alt3 X) : D3 z ∈ alt2 X := by
  suffices hh : alt3 X ≤ (alt2 X).comap D3 from hh h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,⟨a,b,c⟩,rfl⟩
  change D3 (atom (flip3 i (a,b,c)) + atom (a,b,c)) ∈ alt2 X
  fin_cases i
  · convert alt2_mem b a using 1
    simp [D3,flip3]
    abel
  · convert alt2_mem c b using 1
    simp [D3,flip3]
    abel

theorem alt4_boundary {w : Free (Four X)} (h : w ∈ alt4 X) : D4 w ∈ alt3 X := by
  suffices hh : alt4 X ≤ (alt3 X).comap D4 from hh h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,⟨a,b,c,d⟩,rfl⟩
  change D4 (atom (flip4 i (a,b,c,d)) + atom (a,b,c,d)) ∈ alt3 X
  fin_cases i
  · convert (alt3 X).sub_mem (alt3_mem 0 (a,b,d)) (alt3_mem 0 (a,b,c)) using 1
    simp [D4,flip4,flip3,d4]
    abel
  · convert (alt3 X).sub_mem (alt3_mem 0 (b,c,d)) (alt3_mem 1 (a,b,c)) using 1
    simp [D4,flip4,flip3,d4]
    abel
  · convert (alt3 X).sub_mem (alt3_mem 1 (b,c,d)) (alt3_mem 1 (a,c,d)) using 1
    simp [D4,flip4,flip3,d4]
    abel

def join2 (p : X) : Free (X × X) →ₗ[ℚ] Free (Three X) := push (fun q => (p,q))

theorem cone3 (p : X) (z : Free (Three X)) : D4 (join3 p z) + join2 p (D3 z) = z := by
  have e : D4.comp (join3 p) + (join2 p).comp D3 = LinearMap.id := by
    apply checkAtoms
    rintro ⟨a,b,c⟩
    simp [D3,D4,d4,join2,join3,prepend4]
  exact DFunLike.congr_fun e z

theorem join3_mod (p : X) {z : Free (Three X)} (h : D3 z ∈ alt2 X) :
    D4 (join3 p z) - z ∈ alt3 X := by
  have h2 : alt2 X ≤ (alt3 X).comap (join2 p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    change join2 p (atom (a,b) + atom (b,a)) ∈ alt3 X
    rw [map_add,join2,push_atom,push_atom]
    exact alt3_mem 1 (p,b,a)
  have he := cone3 p z
  rw [← eq_sub_iff_add_eq] at he
  rw [he, sub_right_comm, sub_self, zero_sub]
  exact (alt3 X).neg_mem (h2 h)

end BeilinsonSoule.Moving

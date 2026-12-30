module

public import BeilinsonSoule.MovingTriangles

/-!
One family of maps fixing a point, and one involution. Simultaneous
lifting of a triple is tested in the original chain spaces, modulo
alternation. No finiteness of the set of vertices or group is needed.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

variable {G X : Type*} [Group G] [MulAction G X]

def affine3 (H : Set G) (X : Type*) [MulAction G X] : Submodule ℚ (Free (Three X)) :=
  Submodule.span ℚ {v | ∃ g ∈ H, ∃ t, push (map3 (act g)) t - t = v} ⊔ alt3 X

def affine4 (H : Set G) (X : Type*) [MulAction G X] : Submodule ℚ (Free (Four X)) :=
  Submodule.span ℚ {v | ∃ g ∈ H, ∃ w, jump g w = v} ⊔ alt4 X

def odd3 (s : G) (X : Type*) [MulAction G X] :=
  (alt3 X).comap (push (map3 (act s)) + LinearMap.id)

def odd4 (s : G) (X : Type*) [MulAction G X] :=
  (alt4 X).comap (push (map4 (act s)) + LinearMap.id)

def rowCycles (X : Type*) := (alt3 X).comap D4

def relations (G X : Type*) [Group G] [MulAction G X] :=
  closedMoves (act (G:=G)) ⊔ alt4 X

def rows (G X : Type*) [Group G] [MulAction G X] :=
  fixedRows (act (G:=G)) ⊔ alt4 X

variable {H : Set G} {s : G} {z : Free (Three X)} {w : Free (Four X)}

theorem affine4_jump {g : G} (hg : g ∈ H) (w : Free (Four X)) :
    jump g w ∈ affine4 H X :=
  (le_sup_left : _ ≤ affine4 H X) (Submodule.subset_span ⟨g,hg,w,rfl⟩)

theorem affine4_d (h : w ∈ affine4 H X) : D4 w ∈ affine3 H X := by
  suffices hh : affine4 H X ≤ (affine3 H X).comap D4 from hh h
  refine sup_le (Submodule.span_le.mpr ?_) (fun x hx =>
    (le_sup_right : alt3 X ≤ affine3 H X) (alt4_boundary hx))
  rintro _ ⟨g,hg,u,rfl⟩
  change D4 (jump g u) ∈ affine3 H X
  rw [jump, LinearMap.sub_apply, LinearMap.id_apply, map_sub, natural4]
  exact (le_sup_left : _ ≤ affine3 H X) (Submodule.subset_span ⟨g,hg,_,rfl⟩)

theorem affine3_join (p : X) (hp : ∀ g ∈ H, g • p = p)
    (h : z ∈ affine3 H X) : join3 p z ∈ affine4 H X := by
  suffices hh : affine3 H X ≤ (affine4 H X).comap (join3 p) from hh h
  refine sup_le (Submodule.span_le.mpr ?_) (fun x hx =>
    (le_sup_right : alt4 X ≤ affine4 H X) (alt_head p hx))
  rintro _ ⟨g,hg,t,rfl⟩
  change join3 p (push (map3 (act g)) t - t) ∈ affine4 H X
  have e := affine4_jump hg (join3 p t)
  rwa [jump, LinearMap.sub_apply, LinearMap.id_apply, join3_natural,
    show act g p = p from hp g hg, ← map_sub (join3 p)] at e

theorem affine4_close (p : X) (hp : ∀ g ∈ H, g • p = p)
    (h : w ∈ affine4 H X) (hw : D4 w ∈ alt3 X) : w ∈ relations G X := by
  let L : Free (Four X) →ₗ[ℚ] Free (Four X) := LinearMap.id - (join3 p).comp D4
  have hh : affine4 H X ≤ (relations G X).comap L := by
    refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨g,hg,u,rfl⟩
      exact (le_sup_left : closedMoves (act (G:=G)) ≤ relations G X)
        (localized g p (hp g hg) u)
    · intro u hu
      exact (le_sup_right : alt4 X ≤ relations G X)
        ((alt4 X).sub_mem hu (alt_head p (alt4_boundary hu)))
  have a : w - join3 p (D4 w) ∈ relations G X := hh h
  have b : join3 p (D4 w) ∈ relations G X :=
    (le_sup_right : alt4 X ≤ _) (alt_head p hw)
  simpa only [sub_add_cancel] using (relations G X).add_mem a b

theorem odd4_d (h : w ∈ odd4 s X) : D4 w ∈ odd3 s X := by
  rw [odd4, Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply] at h
  rw [odd3, Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply]
  simpa only [map_add, natural4] using alt4_boundary h

theorem odd4_jump (hs : s*s = 1) (w : Free (Four X)) : jump s w ∈ odd4 s X := by
  rw [odd4, Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply]
  rw [jump,LinearMap.sub_apply,LinearMap.id_apply,map_sub,← act_mul,hs,
      act_id,sub_add_sub_cancel,sub_self]
  exact Submodule.zero_mem _

theorem odd4_alt (h : w ∈ alt4 X) : w ∈ odd4 s X := by
  rw [odd4, Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply]
  exact (alt4 X).add_mem (alt4_image (act s) h) h

theorem half_cancel {V : Type*} [AddCommGroup V] [Module ℚ V] (L : Submodule ℚ V)
    {x : V} (h : x+x ∈ L) : x ∈ L := by
  rw [← two_smul ℚ x] at h
  simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℚ) ≠ 0),one_smul]
    using L.smul_mem (2:ℚ)⁻¹ h

theorem odd4_close (p : X) (h : w ∈ odd4 s X) (hw : D4 w ∈ alt3 X) :
    w ∈ relations G X := by
  let q := push (prepend5 p) w
  have e : w - D5 q ∈ alt4 X := correct_frame p hw
  have e' : jump s (w - D5 q) ∈ alt4 X := (alt4 X).sub_mem (alt4_image _ e) e
  have l : alt4 X ≤ relations G X := le_sup_right
  have b : jump s (D5 q) ∈ relations G X :=
    (le_sup_left : closedMoves (act (G:=G)) ≤ relations G X) (jump_mem _ (D4_D5 _))
  have b' : jump s w ∈ relations G X := by
    simpa only [← map_add, sub_add_cancel] using (relations G X).add_mem (l e') b
  rw [odd4, Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply] at h
  have a : push (map4 (act s)) w + w ∈ relations G X := l h
  apply half_cancel
  convert (relations G X).sub_mem a b' using 1
  rw [jump,LinearMap.sub_apply,LinearMap.id_apply]
  abel

theorem odd3_lift (p : X) (hs : s*s = 1) (h : z ∈ odd3 s X) (hz : D3 z ∈ alt2 X) :
    ∃ b ∈ odd4 s X, D4 b - z ∈ alt3 X := by
  let w := join3 p z
  have e : D4 w - z ∈ alt3 X := join3_mod p hz
  let b := (- (2:ℚ)⁻¹) • jump s w
  refine ⟨b, (odd4 s X).smul_mem _ (odd4_jump hs w), ?_⟩
  rw [odd3, Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply] at h
  have a : push (map3 (act s)) z + z ∈ alt3 X := h
  have k := (alt3 X).sub_mem ((alt3 X).sub_mem e (alt3_image (act s) e)) a
  convert (alt3 X).smul_mem (2:ℚ)⁻¹ k using 1
  simp only [b,map_smul,jump,LinearMap.sub_apply,LinearMap.id_apply,map_sub,natural4]
  module

end BeilinsonSoule.Moving

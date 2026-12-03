import Mathlib

/-!
Visibilité dans un quadrant de Poisson, MathOverflow 334845, question de Joseph O'Rourke.
Aire des bandes qui encadrent les tubes des rayons d'une grille. Les coordonnées sont
prises dans le repère orthonormé dont l'axe horizontal pointe vers l'arbre inséré.
-/
namespace OrchardTubeArea

open Set MeasureTheory
open scoped ENNReal

/-- Bande ouverte verticalement entre les deux droites de pentes a et b, élargie de R. -/
def band (k l a b R : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun x => a*x-R) (fun x => b*x+R) (Ioc k l)

theorem measurable_band (k l a b R : ℝ) : MeasurableSet (band k l a b R) := by
  exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioc

theorem band_volume {k l a b R : ℝ} (hk : 0 ≤ k) (hl : k ≤ l) (hab : a ≤ b) (hR : 0 ≤ R) :
    volume (band k l a b R) =
      ENNReal.ofReal ((b-a)*(l^2-k^2)/2 + 2*R*(l-k)) := by
  change (volume : Measure ℝ).prod volume (regionBetween _ _ _) = _
  have hf : Continuous (fun x : ℝ => a*x-R) := by fun_prop
  have hg : Continuous (fun x : ℝ => b*x+R) := by fun_prop
  rw [volume_regionBetween_eq_integral (hf.integrableOn_Ioc) (hg.integrableOn_Ioc)
    measurableSet_Ioc (fun x hx => by
      have h := mul_le_mul_of_nonneg_right hab (hk.trans hx.1.le)
      linarith)]
  congr 1
  rw [← intervalIntegral.integral_of_le hl]
  have he : ((fun x : ℝ => b*x+R) - fun x : ℝ => a*x-R) =
      fun x => (b-a)*x + (2*R) := by funext x; simp only [Pi.sub_apply]; ring
  rw [he, intervalIntegral.integral_add ((by fun_prop : Continuous (fun x : ℝ => (b-a)*x)).intervalIntegrable k l)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Tube euclidien de rayon R autour du segment x ↦ (x,a*x), 0 ≤ x ≤ l. -/
def tube (l a R : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ u ∈ Icc 0 l, (p.1-u)^2+(p.2-a*u)^2 < R^2}

theorem tube_open (l a R : ℝ) : IsOpen (tube l a R) := by
  have he : tube l a R = ⋃ u ∈ Icc 0 l,
      {p : ℝ × ℝ | (p.1-u)^2+(p.2-a*u)^2 < R^2} := by ext; simp [tube]
  rw [he]
  apply isOpen_iUnion
  intro u
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (by fun_prop) continuous_const

theorem tube_of_vertical {l a R x y : ℝ} (hx : x ∈ Icc 0 l) (hy : |y-a*x| < R) :
    (x,y) ∈ tube l a R := by
  refine ⟨x,hx,?_⟩
  change (x-x)^2+(y-a*x)^2 < R^2
  linarith only [sq_lt_sq' (abs_lt.mp hy).1 (abs_lt.mp hy).2]

/-- Si les bandes des deux pentes extrêmes se recouvrent, elles contiennent toute la bande. -/
theorem band_subset_tubes {k l L a b R : ℝ} (hk : 0 ≤ k) (hL : l ≤ L)
    (hab : a ≤ b) (hgap : (b-a)*l < 2*R) :
    band k l a b R ⊆ tube L a R ∪ tube L b R := by
  rintro ⟨x,y⟩ ⟨⟨hx0,hxl⟩,hyl,hyh⟩
  have hx : x ∈ Icc 0 L := ⟨hk.trans hx0.le, hxl.trans hL⟩
  change a*x-R < y at hyl
  change y < b*x+R at hyh
  have h := mul_le_mul_of_nonneg_left hxl (sub_nonneg.mpr hab)
  by_cases ha : y < a*x+R
  · exact Or.inl (tube_of_vertical hx (abs_lt.mpr ⟨by linarith, by linarith⟩))
  · exact Or.inr (tube_of_vertical hx (abs_lt.mpr ⟨by linarith, by linarith⟩))

/-- La distance euclidienne au segment contrôle ses écarts horizontal et vertical. -/
theorem tube_bounds {l a R x y : ℝ} (hR : 0 < R) (h : (x,y) ∈ tube l a R) :
    -R < x ∧ x < l+R ∧ |y-a*x| < R*(1+|a|) := by
  obtain ⟨u,hu,hd⟩ := h
  change (x-u)^2+(y-a*u)^2 < R^2 at hd
  have hx : |x-u| < R := by nlinarith [sq_abs (x-u),sq_nonneg (y-a*u),abs_nonneg (x-u)]
  have hy : |y-a*u| < R := by nlinarith [sq_abs (y-a*u),sq_nonneg (x-u),abs_nonneg (y-a*u)]
  have hdist : |y-a*x| ≤ |y-a*u| + |a| * |x-u| := by
    calc
      _ = |(y-a*u) - a*(x-u)| := by congr 1; ring
      _ ≤ _ := by simpa [abs_mul] using abs_sub (y-a*u) (a*(x-u))
  have hh := abs_lt.mp hx
  refine ⟨by linarith [hu.1, hh.1], by linarith [hu.2,hh.2], ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.le (abs_nonneg a)]

/-- Réunion des tubes de pentes appartenant à S. -/
def family (l : ℝ) (S : Set ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  ⋃ a ∈ S, tube l a R

theorem family_open (l : ℝ) (S : Set ℝ) (R : ℝ) : IsOpen (family l S R) :=
  isOpen_iUnion fun a => isOpen_iUnion fun _ => tube_open l a R

def cap (i j R : ℝ) : Set (ℝ × ℝ) := (Ioc i j) ×ˢ (Ioo (-1-R) (1+R))

theorem cap_volume {i j R : ℝ} (hij : i ≤ j) :
    volume (cap i j R) = ENNReal.ofReal ((j-i)*(2+2*R)) := by
  rw [cap, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hij)]
  congr 1
  ring

theorem family_subset_bands {l a b R M : ℝ} {S : Set ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hML : M*l ≤ 1)
    (hS : ∀ w ∈ S, a ≤ w ∧ w ≤ b ∧ |w| ≤ M) :
    family l S R ⊆ band 0 l a b (R*(1+M)) ∪ (cap (-R) 0 R ∪ cap l (l+R) R) := by
  rintro ⟨x,y⟩ h
  obtain ⟨w, hwS, hw⟩ : ∃ w ∈ S, (x,y) ∈ tube l w R := by simpa [family] using h
  obtain ⟨haw,hwb,hwM⟩ := hS w hwS
  obtain ⟨hx0,hxL,hy⟩ := tube_bounds hR hw
  obtain ⟨u,hu,hd⟩ := hw
  change (x-u)^2+(y-w*u)^2 < R^2 at hd
  have hv : |y-w*u| < R := by
    nlinarith [sq_abs (y-w*u),sq_nonneg (x-u),abs_nonneg (y-w*u)]
  have hwu : |w*u| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_mul hwM hu.2 hu.1 hM).trans hML
  have hyB : y ∈ Ioo (-1-R) (1+R) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hv
    obtain ⟨h₃,h₄⟩ := abs_le.mp hwu
    exact ⟨by linarith, by linarith⟩
  by_cases hx : 0 < x
  · by_cases hxl : x ≤ l
    · apply Or.inl
      refine ⟨⟨hx,hxl⟩,?_,?_⟩
      · change a*x-R*(1+M) < y
        have he := (abs_lt.mp hy).1
        nlinarith [mul_le_mul_of_nonneg_right haw hx.le,
          mul_le_mul_of_nonneg_left hwM hR.le]
      · change y < b*x+R*(1+M)
        have he := (abs_lt.mp hy).2
        nlinarith [mul_le_mul_of_nonneg_right hwb hx.le,
          mul_le_mul_of_nonneg_left hwM hR.le]
    · exact Or.inr (Or.inr ⟨⟨lt_of_not_ge hxl,hxL.le⟩,hyB⟩)
  · exact Or.inr (Or.inl ⟨⟨hx0,le_of_not_gt hx⟩,hyB⟩)

/-- Le quadrant de départ, écrit dans le repère tourné (cos θ = c, sin θ = d). -/
def wedge (c d : ℝ) : Set (ℝ × ℝ) := {p | d*p.2 ≤ c*p.1 ∧ -(c*p.2) ≤ d*p.1}

theorem band_subset_wedge {k l a b R c d : ℝ}
    (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : |a| * l ≤ 1) (hb : |b| * l ≤ 1)
    (hleft : d*(1+R) ≤ c*k) (hright : c*(1+R) ≤ d*k) :
    band k l a b R ⊆ wedge c d := by
  rintro ⟨x,y⟩ ⟨⟨hx0,hxl⟩,hyl,hyh⟩
  change a*x-R < y at hyl
  change y < b*x+R at hyh
  have hx := hk.trans hx0.le
  have hax : |a*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hxl (abs_nonneg a)).trans ha
  have hbx : |b*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hxl (abs_nonneg b)).trans hb
  have htop : y ≤ 1+R := by linarith [(abs_le.mp hbx).2]
  have hbot : -y ≤ 1+R := by linarith [(abs_le.mp hax).1]
  exact ⟨(mul_le_mul_of_nonneg_left htop hd).trans
      (hleft.trans (mul_le_mul_of_nonneg_left hx0.le hc)),
    by simpa only [mul_neg] using ((mul_le_mul_of_nonneg_left hbot hc).trans
      (hright.trans (mul_le_mul_of_nonneg_left hx0.le hd)))⟩

/-- Inégalités d'aire finies, pour les rayons et toute région D qui contient la bande intérieure. -/
theorem area_bounds {k l L a b R M : ℝ} {S : Set ℝ} {D : Set (ℝ × ℝ)}
    (hk : 0 ≤ k) (hkl : k ≤ l) (hlL : l ≤ L)
    (hR : 0 < R) (hM : 0 ≤ M) (hML : M*L ≤ 1) (hab : a ≤ b)
    (ha : a ∈ S) (hb : b ∈ S) (hS : ∀ w ∈ S, a ≤ w ∧ w ≤ b ∧ |w| ≤ M)
    (hgap : (b-a)*l < 2*R) (hinside : band k l a b R ⊆ D) :
    (b-a)*(l^2-k^2)/2 + 2*R*(l-k) ≤ volume.real (family L S R ∩ D) ∧
    volume.real (family L S R ∩ D) ≤
      (b-a)*L^2/2 + 2*(R*(1+M))*L + 2*R*(2+2*R) := by
  have hL : 0 ≤ L := hk.trans (hkl.trans hlL)
  have hmr : 0 ≤ R*(1+M) := by positivity
  have h₁ := family_subset_bands (a := a) (b := b) hR hM hML hS
  have h₂ : family L S R ∩ D ⊆
      band 0 L a b (R*(1+M)) ∪ (cap (-R) 0 R ∪ cap L (L+R) R) :=
    inter_subset_left.trans h₁
  have h₃ : band k l a b R ⊆ family L S R ∩ D := by
    intro p hp
    refine ⟨?_,hinside hp⟩
    rcases band_subset_tubes hk hlL hab hgap hp with h | h
    · exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,h⟩⟩
    · exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,h⟩⟩
  have hc : volume (family L S R ∩ D) ≤
      volume (band 0 L a b (R*(1+M))) + (volume (cap (-R) 0 R) + volume (cap L (L+R) R)) :=
    (measure_mono h₂).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  rw [band_volume le_rfl hL hab hmr, cap_volume (by linarith : -R ≤ 0),
    cap_volume (by linarith : L ≤ L+R)] at hc
  have hc0 : 0 ≤ (0-(-R))*(2+2*R) := by nlinarith [sq_nonneg R]
  have hc1 : 0 ≤ (L+R-L)*(2+2*R) := by nlinarith [sq_nonneg R]
  have hba : 0 ≤ b-a := sub_nonneg.mpr hab
  have hb0 : 0 ≤ (b-a)*(L^2-0^2)/2 + 2*(R*(1+M))*(L-0) := by
    norm_num
    positivity
  rw [← ENNReal.ofReal_add hc0 hc1, ← ENNReal.ofReal_add hb0 (add_nonneg hc0 hc1)] at hc
  have huv : volume (family L S R ∩ D) ≤
      ENNReal.ofReal ((b-a)*L^2/2 + 2*(R*(1+M))*L + 2*R*(2+2*R)) := by
    convert hc using 2
    ring
  have h₄ : volume (band k l a b R) ≤ volume (family L S R ∩ D) := measure_mono h₃
  rw [band_volume hk hkl hab hR.le] at h₄
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top huv)).mp h₄,
    ENNReal.toReal_le_of_le_ofReal (by positivity) huv⟩

/-- Lorsque la cible recule à distance s, les pentes deviennent w/s. Après division par s,
seules les deux hauteurs extrêmes déterminent l'aire du tube réuni dans le quadrant. -/
theorem tendsto_family_area {W : Set ℝ} {a b α R c d : ℝ} (ha : a ∈ W) (hb : b ∈ W)
    (hW : W ⊆ Icc a b) (ha1 : -1 ≤ a) (hb1 : b ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hR : 0 < R) (hc : 0 < c) (hd : 0 < d)
    (hwidth : α*(b-a) ≤ 2*R) :
    Filter.Tendsto (fun s : ℝ => s⁻¹ * volume.real
      (family (α*s) ((fun w => w/s) '' W) R ∩ wedge c d)) Filter.atTop
      (nhds (2*R*α+(b-a)*α^2/2)) := by
  let k := max (d*(1+R)/c) (c*(1+R)/d)
  have hk : 0 ≤ k := le_trans (by positivity : 0 ≤ d*(1+R)/c) (le_max_left _ _)
  have hleft : d*(1+R) ≤ c*k := by
    rw [mul_comm c k]
    exact (div_le_iff₀ hc).mp (le_max_left _ _)
  have hright : c*(1+R) ≤ d*k := by
    rw [mul_comm d k]
    exact (div_le_iff₀ hd).mp (le_max_right _ _)
  let lo : ℝ → ℝ := fun z => (b-a)*((α-z)^2-(k*z)^2)/2+2*R*(α-(1+k)*z)
  let hi : ℝ → ℝ := fun z => (b-a)*α^2/2+2*R*(1+z)*α+2*R*(2+2*R)*z
  have hbr : ∀ᶠ s : ℝ in Filter.atTop,
      lo s⁻¹ ≤ s⁻¹*volume.real (family (α*s) ((fun w => w/s) '' W) R ∩ wedge c d) ∧
      s⁻¹*volume.real (family (α*s) ((fun w => w/s) '' W) R ∩ wedge c d) ≤ hi s⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((k+1)/α))] with s hs0
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs0)
    have hks : k ≤ α*s-1 := by
      have h := (div_le_iff₀ hα).mp ((le_max_right _ _).trans hs0)
      linarith
    have hl := hk.trans hks
    have hba := (hW ha).2
    have hgap : (b/s-a/s)*(α*s-1) < 2*R := by
      have he : (b/s-a/s)*(α*s-1) = α*(b-a)-(b-a)/s := by field_simp
      rw [he]
      rcases eq_or_lt_of_le hba with he | h
      · simpa [he] using (show 0 < 2*R by positivity)
      · linarith [div_pos (sub_pos.mpr h) hs]
    have hM : 0 ≤ 1/s := by positivity
    have hML : (1/s)*(α*s) ≤ 1 := by
      convert hα1 using 1
      field_simp
    have hS : ∀ u ∈ (fun w : ℝ => w/s) '' W, a/s ≤ u ∧ u ≤ b/s ∧ |u| ≤ 1/s := by
      rintro _ ⟨w,hw,rfl⟩
      obtain ⟨hw1,hw2⟩ := hW hw
      refine ⟨div_le_div_of_nonneg_right hw1 hs.le,div_le_div_of_nonneg_right hw2 hs.le,?_⟩
      rw [abs_div,abs_of_pos hs]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨ha1.trans hw1, hw2.trans hb1⟩) hs.le
    have haS : a/s ∈ (fun w : ℝ => w/s) '' W := mem_image_of_mem _ ha
    have hbS : b/s ∈ (fun w : ℝ => w/s) '' W := mem_image_of_mem _ hb
    have hbound {w : ℝ} (hw : |w| ≤ 1/s) : |w| * (α*s-1) ≤ 1 :=
      (mul_le_mul hw (by linarith : α*s-1 ≤ α*s) hl hM).trans hML
    have hin := band_subset_wedge hk hc.le hd.le (hbound (hS _ haS).2.2)
      (hbound (hS _ hbS).2.2) hleft hright
    obtain ⟨hlo,hhi⟩ := area_bounds hk hks (by linarith : α*s-1 ≤ α*s) hR hM hML
      (div_le_div_of_nonneg_right hba hs.le) haS hbS hS hgap hin
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hs.le))
      apply le_of_eq
      dsimp [lo]
      field_simp
      ring
    · apply le_trans (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hs.le))
      apply le_of_eq
      dsimp [hi]
      field_simp
  have f (g : ℝ → ℝ) (hg : Continuous g) :
      Filter.Tendsto (fun s : ℝ => g s⁻¹) Filter.atTop (nhds (g 0)) :=
    hg.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hlo0 : lo 0 = 2*R*α+(b-a)*α^2/2 := by dsimp [lo]; ring
  have hhi0 : hi 0 = 2*R*α+(b-a)*α^2/2 := by dsimp [hi]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun s : ℝ => lo s⁻¹)
    (h := fun s : ℝ => hi s⁻¹)
  · rw [← hlo0]
    exact f lo (by dsimp [lo]; fun_prop)
  · rw [← hhi0]
    exact f hi (by dsimp [hi]; fun_prop)
  · exact hbr.mono fun _ hh => hh.1
  · exact hbr.mono fun _ hh => hh.2

#print axioms band_volume
#print axioms band_subset_tubes
#print axioms tube_bounds
#print axioms family_subset_bands
#print axioms cap_volume
#print axioms band_subset_wedge
#print axioms area_bounds
#print axioms tendsto_family_area
end OrchardTubeArea

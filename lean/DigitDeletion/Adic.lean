import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 1: the ring `ℤ_R` and the digit deletion maps `D_c`

`ℤ_R = lim ℤ/R^nℤ` is modelled as the subring of `∏ₙ ZMod (R^n)` of compatible residues.
For a divisor `c` of `R`, `[z]_{c,n}` is the representative of `z mod c^n` in `[0, c^n)` and
`D_c^n z = (z - [z]_{c,n}) / c^n`; division is unique because `ℤ_R` has no `c`-torsion.

We prove:
* existence and uniqueness of the division (`exists_pow_mul`, `pow_mul_eq_zero`);
* `D_c` extends `j ↦ ⌊j / c⌋` on `ℕ` (`Dn_natCast`), `D_c^{m+n} = D_c^n ∘ D_c^m`, `D_c^n = (D_c)^[n]`;
* the digits removed by `D_c` are the base-`c` digits of `z` (`res_one_Dn`);
* the second coordinate of the shift formula (2.1) (`resHom_Dn_mul`);
* existence of the entropy `h_c(F)` by submultiplicativity of prefix counts (`entropy_exists`);
* the counting step in the proof of Theorem 1.2: depth-`m` cylinders of `X ∩ W` are at most the
  product of the `p`- and `q`-prefix counts, and an affine unit map preserves prefix counts.
-/

namespace DigitDeletion

set_option linter.unusedSectionVars false

open Finset Filter Topology

/-- The subring of compatible residue sequences. -/
def ZRsub (R : ℕ) : Subring (∀ n : ℕ, ZMod (R ^ n)) where
  carrier := {x | ∀ n, ZMod.castHom (pow_dvd_pow R n.le_succ) (ZMod (R ^ n)) (x (n + 1)) = x n}
  mul_mem' {a b} ha hb n := by
    simp only [Set.mem_setOf_eq] at *
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, ha n, hb n]
  one_mem' n := by show ZMod.castHom _ _ 1 = 1; exact map_one _
  add_mem' {a b} ha hb n := by
    simp only [Set.mem_setOf_eq] at *
    rw [Pi.add_apply, Pi.add_apply, map_add, ha n, hb n]
  zero_mem' n := by simp
  neg_mem' {a} ha n := by
    simp only [Set.mem_setOf_eq] at *
    rw [Pi.neg_apply, Pi.neg_apply, map_neg, ha n]

/-- The ring `ℤ_R` of `R`-adic integers. -/
abbrev ZR (R : ℕ) := ↥(ZRsub R)

variable {R : ℕ} [NeZero R]

/-- Reduction `ℤ_R → ℤ/R^n`. -/
def trunc (n : ℕ) : ZR R →+* ZMod (R ^ n) :=
  (Pi.evalRingHom (fun n => ZMod (R ^ n)) n).comp (ZRsub R).subtype

/-- The representative of `z mod R^n` in `[0, R^n)`. -/
def v (n : ℕ) (x : ZR R) : ℕ := (trunc n x).val

lemma v_lt (n : ℕ) (x : ZR R) : v n x < R ^ n := ZMod.val_lt _

lemma ext_trunc {x y : ZR R} (h : ∀ k, trunc k x = trunc k y) : x = y :=
  Subtype.ext (funext h)

lemma trunc_succ (n : ℕ) (x : ZR R) :
    ZMod.castHom (pow_dvd_pow R n.le_succ) _ (trunc (n + 1) x) = trunc n x := x.2 n

lemma v_succ (n : ℕ) (x : ZR R) : v n x = v (n + 1) x % R ^ n := by
  have e : trunc n x = ((v (n + 1) x : ℕ) : ZMod (R ^ n)) := by
    rw [← trunc_succ, ZMod.castHom_apply, ZMod.cast_eq_val]; rfl
  show (trunc n x).val = _
  rw [e, ZMod.val_natCast]

lemma v_mod {m n : ℕ} (h : m ≤ n) (x : ZR R) : v m x = v n x % R ^ m := by
  induction n, h using Nat.le_induction with
  | base => rw [Nat.mod_eq_of_lt (v_lt m x)]
  | succ n hmn ih => rw [ih, v_succ n x, Nat.mod_mod_of_dvd _ (pow_dvd_pow R hmn)]

lemma trunc_eq_v {m n : ℕ} (h : m ≤ n) (x : ZR R) : trunc m x = ((v n x : ℕ) : ZMod (R ^ m)) := by
  rw [← ZMod.natCast_zmod_val (trunc m x), ZMod.natCast_eq_natCast_iff']
  show v m x % R ^ m = v n x % R ^ m
  rw [Nat.mod_eq_of_lt (v_lt m x), v_mod h x]

lemma ext_v {x y : ZR R} (h : ∀ n, v n x = v n y) : x = y :=
  ext_trunc (fun n => ZMod.val_injective _ (h n))

lemma v_zero_right (n : ℕ) : v n (0 : ZR R) = 0 := by simp [v]

lemma v_natCast (n j : ℕ) : v n (j : ZR R) = j % R ^ n := by
  simp [v, map_natCast, ZMod.val_natCast]

/-! ### Residues modulo powers of a divisor -/

variable {c : ℕ} [NeZero c]

/-- `z ↦ z mod c^n`, for `c ∣ R`. -/
def resHom (hc : c ∣ R) (n : ℕ) : ZR R →+* ZMod (c ^ n) :=
  (ZMod.castHom (pow_dvd_pow_of_dvd hc n) _).comp (trunc n)

/-- `[z]_{c,n}`, the representative of `z mod c^n` in `[0, c^n)`. -/
def res (hc : c ∣ R) (n : ℕ) (x : ZR R) : ℕ := (resHom hc n x).val

lemma res_lt (hc : c ∣ R) (n : ℕ) (x : ZR R) : res hc n x < c ^ n := ZMod.val_lt _

lemma resHom_eq (hc : c ∣ R) {n k : ℕ} (h : n ≤ k) (x : ZR R) :
    resHom hc n x = ((v k x : ℕ) : ZMod (c ^ n)) := by
  simp only [resHom, RingHom.comp_apply, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [ZMod.natCast_eq_natCast_iff']
  show v n x % c ^ n = _
  rw [v_mod h x, Nat.mod_mod_of_dvd _ (pow_dvd_pow_of_dvd hc n)]

lemma res_eq (hc : c ∣ R) {n k : ℕ} (h : n ≤ k) (x : ZR R) : res hc n x = v k x % c ^ n := by
  rw [res, resHom_eq hc h, ZMod.val_natCast]

lemma resHom_natCast_res (hc : c ∣ R) (n : ℕ) (x : ZR R) :
    resHom hc n ((res hc n x : ℕ) : ZR R) = resHom hc n x := by
  rw [map_natCast, res, ZMod.natCast_zmod_val]

/-- `ℤ_R` has no `c`-torsion. -/
lemma pow_mul_eq_zero (hc : c ∣ R) {n : ℕ} {y : ZR R} (h : (c : ZR R) ^ n * y = 0) : y = 0 := by
  apply ext_v
  intro k
  have h1 : trunc (k + n) ((c : ZR R) ^ n * y) = 0 := by rw [h, map_zero]
  rw [map_mul, map_pow, map_natCast] at h1
  have h2 : ((c ^ n * v (k + n) y : ℕ) : ZMod (R ^ (k + n))) = 0 := by
    push_cast
    rw [show ((v (k + n) y : ℕ) : ZMod _) = trunc (k + n) y from ZMod.natCast_zmod_val _]
    exact h1
  rw [ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨e, he⟩ := pow_dvd_pow_of_dvd hc n
  rw [pow_add, he, show R ^ k * (c ^ n * e) = c ^ n * (R ^ k * e) by ring] at h2
  have hc0 : 0 < c ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne c)) n
  have h3 : R ^ k ∣ v (k + n) y :=
    (Dvd.intro e rfl).trans ((Nat.mul_dvd_mul_iff_left hc0).1 h2)
  rw [v_mod (Nat.le_add_right k n) y, Nat.mod_eq_zero_of_dvd h3, v_zero_right]

/-- Division by `c^n` is possible in the kernel of `z ↦ z mod c^n`. -/
lemma exists_pow_mul (hc : c ∣ R) {n : ℕ} {z : ZR R} (h : resHom hc n z = 0) :
    ∃ y : ZR R, (c : ZR R) ^ n * y = z := by
  have hd : ∀ k, c ^ n ∣ v (k + n) z := fun k => by
    rw [resHom_eq hc (Nat.le_add_left n k), ZMod.natCast_eq_zero_iff] at h; exact h
  obtain ⟨e, he⟩ := pow_dvd_pow_of_dvd hc n
  have hc0 : 0 < c ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne c)) n
  refine ⟨⟨fun k => ((v (k + n) z / c ^ n : ℕ) : ZMod (R ^ k)), fun k => ?_⟩, ?_⟩
  · rw [map_natCast, ZMod.natCast_eq_natCast_iff']
    obtain ⟨a', ha'⟩ := hd (k + 1)
    obtain ⟨b', hb'⟩ := hd k
    have hm : v (k + n) z = v (k + 1 + n) z % R ^ (k + n) := v_mod (by omega) z
    have hdm := Nat.mod_add_div (v (k + 1 + n) z) (R ^ (k + n))
    rw [← hm, pow_add, he] at hdm
    rw [ha', hb', Nat.mul_div_cancel_left _ hc0, Nat.mul_div_cancel_left _ hc0]
    have : a' = b' + R ^ k * (e * (v (k + 1 + n) z / (R ^ k * (c ^ n * e)))) := by
      have h' : c ^ n * a' = c ^ n * (b' + R ^ k * (e * (v (k + 1 + n) z / (R ^ k * (c ^ n * e))))) := by
        rw [← ha']; nth_rewrite 1 [← hdm]; rw [hb']; ring
      exact Nat.eq_of_mul_eq_mul_left hc0 h'
    rw [this, Nat.add_mul_mod_self_left]
  · apply ext_trunc
    intro k
    rw [map_mul, map_pow, map_natCast]
    show (c : ZMod (R ^ k)) ^ n * ((v (k + n) z / c ^ n : ℕ) : ZMod (R ^ k)) = trunc k z
    rw [trunc_eq_v (Nat.le_add_right k n) z, ← Nat.cast_pow, ← Nat.cast_mul,
      Nat.mul_div_cancel' (hd k)]

/-- `[z]_{c,n}` and `z - [z]_{c,n}` lies in `c^n ℤ_R`. -/
lemma resHom_sub_res (hc : c ∣ R) (n : ℕ) (z : ZR R) :
    resHom hc n (z - (res hc n z : ZR R)) = 0 := by
  rw [map_sub, resHom_natCast_res, sub_self]

/-- `D_c^n z = (z - [z]_{c,n}) / c^n`. -/
noncomputable def Dn (hc : c ∣ R) (n : ℕ) (z : ZR R) : ZR R :=
  Classical.choose (exists_pow_mul hc (resHom_sub_res hc n z))

lemma Dn_spec (hc : c ∣ R) (n : ℕ) (z : ZR R) :
    (c : ZR R) ^ n * Dn hc n z = z - (res hc n z : ZR R) :=
  Classical.choose_spec (exists_pow_mul hc (resHom_sub_res hc n z))

lemma z_eq (hc : c ∣ R) (n : ℕ) (z : ZR R) : z = (res hc n z : ZR R) + (c : ZR R) ^ n * Dn hc n z := by
  rw [Dn_spec]; ring

/-- Uniqueness: if `z = a + c^n y` with `0 ≤ a < c^n`, then `[z]_{c,n} = a` and `D_c^n z = y`. -/
lemma res_Dn_of_eq (hc : c ∣ R) {n a : ℕ} {z y : ZR R} (ha : a < c ^ n)
    (h : z = (a : ZR R) + (c : ZR R) ^ n * y) : res hc n z = a ∧ Dn hc n z = y := by
  have hres : res hc n z = a := by
    rw [res, h, map_add, map_mul, map_pow, map_natCast, map_natCast, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  refine ⟨hres, ?_⟩
  have h2 := Dn_spec hc n z
  rw [hres] at h2
  have : (c : ZR R) ^ n * (Dn hc n z - y) = 0 := by rw [mul_sub, h2, h]; ring
  exact sub_eq_zero.1 (pow_mul_eq_zero hc this)

/-- `D_c` extends `j ↦ ⌊j / c^n⌋` on the integers. -/
theorem Dn_natCast (hc : c ∣ R) (n j : ℕ) : Dn hc n (j : ZR R) = ((j / c ^ n : ℕ) : ZR R) := by
  have hc0 : 0 < c ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne c)) n
  refine (res_Dn_of_eq hc (Nat.mod_lt j hc0) ?_).2
  conv_lhs => rw [← Nat.mod_add_div j (c ^ n)]
  push_cast; ring

theorem res_natCast (hc : c ∣ R) (n j : ℕ) : res hc n (j : ZR R) = j % c ^ n := by
  have hc0 : 0 < c ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne c)) n
  refine (res_Dn_of_eq hc (Nat.mod_lt j hc0) (y := ((j / c ^ n : ℕ) : ZR R)) ?_).1
  conv_lhs => rw [← Nat.mod_add_div j (c ^ n)]
  push_cast; ring

lemma Dn_zero (hc : c ∣ R) (z : ZR R) : Dn hc 0 z = z :=
  (res_Dn_of_eq hc (a := 0) (by simp) (by simp)).2

/-- `[z]_{c,m+n} = [z]_{c,m} + c^m [D_c^m z]_{c,n}` and `D_c^{m+n} = D_c^n ∘ D_c^m`. -/
theorem res_Dn_add (hc : c ∣ R) (m n : ℕ) (z : ZR R) :
    res hc (m + n) z = res hc m z + c ^ m * res hc n (Dn hc m z) ∧
      Dn hc (m + n) z = Dn hc n (Dn hc m z) := by
  have h1 := res_lt hc m z
  have h2 := res_lt hc n (Dn hc m z)
  have hlt : res hc m z + c ^ m * res hc n (Dn hc m z) < c ^ (m + n) := by
    rw [pow_add]
    calc res hc m z + c ^ m * res hc n (Dn hc m z) < c ^ m + c ^ m * res hc n (Dn hc m z) := by omega
      _ = c ^ m * (res hc n (Dn hc m z) + 1) := by ring
      _ ≤ c ^ m * c ^ n := Nat.mul_le_mul_left _ h2
  refine res_Dn_of_eq hc hlt ?_
  conv_lhs => rw [z_eq hc m z, z_eq hc n (Dn hc m z)]
  push_cast; ring

theorem Dn_iterate (hc : c ∣ R) (n : ℕ) : Dn hc n = (Dn hc 1)^[n] := by
  induction n with
  | zero => funext z; simp [Dn_zero]
  | succ n ih =>
    funext z
    rw [Function.iterate_succ_apply', ← ih, (res_Dn_add hc n 1 z).2]

/-- The digit removed by the `(k+1)`-st application of `D_c` is the `k`-th base-`c` digit. -/
theorem res_one_Dn (hc : c ∣ R) (k : ℕ) (z : ZR R) :
    res hc 1 (Dn hc k z) = res hc (k + 1) z / c ^ k := by
  have h := (res_Dn_add hc k 1 z).1
  have hc0 : 0 < c ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne c)) k
  rw [h, Nat.add_mul_div_left _ _ hc0, Nat.div_eq_of_lt (res_lt hc k z), zero_add]

/-- Second coordinate of the shift formula (2.1): modulo `q^m`, `p^n D_p^n z = z - [z]_{p,n}`;
for coprime `p, q` this is division by a unit. -/
theorem resHom_Dn_mul {q : ℕ} [NeZero q] (hp : c ∣ R) (hq : q ∣ R) (n m : ℕ) (z : ZR R) :
    (c : ZMod (q ^ m)) ^ n * resHom hq m (Dn hp n z) = resHom hq m z - (res hp n z : ZMod (q ^ m)) := by
  have := congrArg (resHom hq m) (Dn_spec hp n z)
  rwa [map_mul, map_pow, map_natCast, map_sub, map_natCast] at this

theorem isUnit_pow_of_coprime {q : ℕ} (hcop : Nat.Coprime c q) (n m : ℕ) :
    IsUnit ((c : ZMod (q ^ m)) ^ n) :=
  (ZMod.unitOfCoprime c (Nat.Coprime.pow_right m hcop)).isUnit.pow n

/-! ### Prefix counts and the entropy `h_c(F)` -/

/-- The set of depth-`n` prefixes `{[z]_{c,n} : z ∈ F}`. -/
def pre (hc : c ∣ R) (F : Set (ZR R)) (n : ℕ) : Set ℕ := res hc n '' F

lemma pre_finite (hc : c ∣ R) (F : Set (ZR R)) (n : ℕ) : (pre hc F n).Finite :=
  (Set.finite_Iio (c ^ n)).subset (by rintro _ ⟨z, -, rfl⟩; exact res_lt hc n z)

/-- Submultiplicativity of the prefix counts of a forward `D_c`-invariant set. -/
theorem pre_ncard_add_le (hc : c ∣ R) {F : Set (ZR R)} (hF : ∀ z ∈ F, Dn hc 1 z ∈ F) (m n : ℕ) :
    (pre hc F (m + n)).ncard ≤ (pre hc F m).ncard * (pre hc F n).ncard := by
  have hFm : ∀ z ∈ F, Dn hc m z ∈ F := by
    intro z hz
    rw [Dn_iterate]
    induction m with
    | zero => exact hz
    | succ m ih => rw [Function.iterate_succ_apply']; exact hF _ ih
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun a => (a % c ^ m, a / c ^ m)) ?_ ?_
    ((pre_finite hc F m).prod (pre_finite hc F n))
  · rintro _ ⟨z, hz, rfl⟩
    have h := (res_Dn_add hc m n z).1
    have hc0 : 0 < c ^ m := pow_pos (Nat.pos_of_ne_zero (NeZero.ne c)) m
    have hlt := res_lt hc m z
    refine ⟨⟨z, hz, ?_⟩, ⟨Dn hc m z, hFm z hz, ?_⟩⟩
    · simp only; rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · simp only; rw [h, Nat.add_mul_div_left _ _ hc0, Nat.div_eq_of_lt hlt, zero_add]
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rw [← Nat.mod_add_div a (c ^ m), ← Nat.mod_add_div b (c ^ m), hab.1, hab.2]

/-- **The entropy `h_c(F)` exists**: `(1/n) log #{[z]_{c,n} : z ∈ F}` converges, for a nonempty
forward `D_c`-invariant set `F`. -/
theorem entropy_exists (hc : c ∣ R) {F : Set (ZR R)} (hne : F.Nonempty)
    (hF : ∀ z ∈ F, Dn hc 1 z ∈ F) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => Real.log (pre hc F n).ncard / n) atTop (𝓝 h) := by
  have hpos : ∀ n, 0 < (pre hc F n).ncard := fun n =>
    (Set.ncard_pos (pre_finite hc F n)).2 (hne.image _)
  have hsub : Subadditive (fun n => Real.log (pre hc F n).ncard) := by
    intro m n
    rw [← Real.log_mul (by exact_mod_cast (hpos m).ne') (by exact_mod_cast (hpos n).ne')]
    apply Real.log_le_log (by exact_mod_cast hpos _)
    exact_mod_cast pre_ncard_add_le hc hF m n
  refine ⟨hsub.lim, hsub.tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos n)) (Nat.cast_nonneg _)

/-! ### Counting for the intersection in Theorem 1.2 -/

/-- A residue modulo `(pq)^m` is determined by the residues modulo `p^m` and `q^m`. -/
theorem v_ncard_inter_le {p q : ℕ} [NeZero p] [NeZero q] (hR : R = p * q)
    (hcop : Nat.Coprime p q) (m : ℕ) (X W : Set (ZR R)) :
    (v m '' (X ∩ W)).ncard ≤
      (pre (Dvd.intro q hR.symm) X m).ncard * (pre (Dvd.intro_left p hR.symm) W m).ncard := by
  set hp : p ∣ R := Dvd.intro q hR.symm
  set hq : q ∣ R := Dvd.intro_left p hR.symm
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun a => (a % p ^ m, a % q ^ m)) ?_ ?_
    ((pre_finite hp X m).prod (pre_finite hq W m))
  · rintro _ ⟨z, ⟨hzX, hzW⟩, rfl⟩
    exact ⟨⟨z, hzX, (res_eq hp le_rfl z)⟩, ⟨z, hzW, (res_eq hq le_rfl z)⟩⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
    simp only [Prod.mk.injEq] at hxy
    have h1 : v m x ≡ v m y [MOD p ^ m] := hxy.1
    have h2 : v m x ≡ v m y [MOD q ^ m] := hxy.2
    have h3 := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow m m hcop)).1 ⟨h1, h2⟩
    rw [← mul_pow, ← hR] at h3
    exact Nat.ModEq.eq_of_lt_of_lt h3 (v_lt m x) (v_lt m y)

/-- An affine map `y ↦ u y + z` with `u` a unit preserves the `q`-prefix counts. -/
theorem pre_affine_ncard (hc : c ∣ R) {u : ZR R} (hu : IsUnit u) (z : ZR R) (Y : Set (ZR R))
    (n : ℕ) : (pre hc ((fun y => u * y + z) '' Y) n).ncard = (pre hc Y n).ncard := by
  set U := resHom hc n u
  set Z := resHom hc n z
  have hU : IsUnit U := hu.map _
  have hφ : Function.Injective (fun a : ZMod (c ^ n) => U * a + Z) := by
    intro a b h
    simpa [hU.mul_right_inj] using h
  have e1 : pre hc ((fun y => u * y + z) '' Y) n =
      (ZMod.val ∘ (fun a : ZMod (c ^ n) => U * a + Z)) '' (resHom hc n '' Y) := by
    ext a
    simp only [pre, Set.mem_image, Function.comp, exists_exists_and_eq_and, res, map_add, map_mul,
      U, Z]
  have e2 : pre hc Y n = ZMod.val '' (resHom hc n '' Y) := by
    ext a; simp [pre, res]
  rw [e1, e2, Set.ncard_image_of_injective _ ((ZMod.val_injective _).comp hφ),
    Set.ncard_image_of_injective _ (ZMod.val_injective _)]

end DigitDeletion

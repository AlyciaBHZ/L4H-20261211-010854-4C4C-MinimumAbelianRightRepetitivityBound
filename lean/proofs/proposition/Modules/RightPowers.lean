import Mathlib

namespace RightPowers
open Finset
variable {r k : ℕ} (w : ℤ → Fin r)

def cnt (i : ℤ) (n : ℕ) (a : Fin r) : ℕ :=
  ∑ t ∈ range n, if w (i+t) = a then 1 else 0

lemma join (i : ℤ) (m n : ℕ) (a : Fin r) :
    cnt w i (m+n) a = cnt w i m a + cnt w (i+m) n a := by
  simp only [cnt,sum_range_add,Nat.cast_add,add_assoc]

lemma leLen (i : ℤ) (n : ℕ) (a : Fin r) : cnt w i n a ≤ n := by
  unfold cnt
  calc
    _ ≤ ∑ _ ∈ range n, (1 : ℕ) := by
      apply sum_le_sum
      intro t _
      split <;> omega
    _ = n := by simp

def Runs (k : ℕ) (i : ℤ) (d : ℕ) : Prop :=
  ∀ j : ℕ, j < k → ∀ a, cnt w (i + j * (d : ℤ)) d a = cnt w i d a

lemma mult {i : ℤ} {d : ℕ} (h : Runs w k i d) (n : ℕ) (hn : n ≤ k) (a : Fin r) :
    cnt w i (n*d) a = n * cnt w i d a := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [Nat.succ_mul,join,ih (by omega),Nat.cast_mul,h n hn,Nat.succ_mul]

def Small (k : ℕ) : Prop := ∀ i, ∃ d, 0 < d ∧ d < k ∧ Runs w k i d

/-- The length d*e overlap compares two local letter frequencies exactly. -/
lemma overlap {i : ℤ} {d e : ℕ} (hd : d < k) (he : e < k)
    (h : Runs w k i d) (g : Runs w k (i+d) e) (a : Fin r) :
    e * cnt w i d a = d * cnt w (i+d) e a := by
  have t := mult w h (e+1) he a
  rw [Nat.succ_mul,Nat.add_comm (e*d),join,Nat.mul_comm e d,
    mult w g d hd.le,Nat.succ_mul] at t
  omega

lemma listCnt (i : ℤ) (n : ℕ) (a : Fin r) :
    (List.ofFn (fun t : Fin n => w (i + (t.val : ℤ)))).count a = cnt w i n a := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.count_append]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    unfold cnt
    rw [sum_range_succ,List.count_cons]
    simp

/-- Following successive periods leaves a final remainder shorter than k. -/
lemma discrepancy (hw : Small w k) (a : Fin r) (A B : ℕ) (hab : A ≤ B)
    (n : ℕ) (i : ℤ) (d : ℕ) (hd : 0 < d) (dk : d < k) (h : Runs w k i d)
    (he : A*d = B*cnt w i d a) :
    cnt w i n a * B ≤ n*A + k*B ∧ n*A ≤ cnt w i n a * B + k*B := by
  induction n using Nat.strong_induction_on generalizing i d with
  | h n ih =>
    by_cases hn : n < d
    · have h1 := Nat.mul_le_mul_right B ((leLen w i n a).trans (hn.trans dk).le)
      have h2 := Nat.mul_le_mul (hn.trans dk).le hab
      omega
    obtain ⟨e,he0,ek,g⟩ := hw (i+d)
    have next : A*e = B*cnt w (i+d) e a := by
      apply Nat.mul_left_cancel hd
      calc
        _ = e*(A*d) := by ring
        _ = B*(e*cnt w i d a) := by rw [he]; ring
        _ = _ := by rw [overlap w dk ek h g]; ring
    have H := ih (n-d) (by omega) (i+d) e he0 ek g next
    have hsplit : cnt w i n a = cnt w i d a + cnt w (i+d) (n-d) a := by
      rw [← join, Nat.add_sub_of_le (by omega)]
    have hs : n*A = d*A + (n-d)*A := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    rw [hsplit,Nat.add_mul,hs,Nat.mul_comm d A,he,Nat.mul_comm B]
    omega

end RightPowers

namespace RightPowers
variable {r k : ℕ} {w : ℤ → Fin r}

/-- A sufficiently long prefix gives the same frequency at adjacent starts. -/
lemma slope (hw : Small w k) {i : ℤ} {d e : ℕ}
    (hd : 0 < d) (dk : d < k) (h : Runs w k i d)
    (he : 0 < e) (ek : e < k) (g : Runs w k (i+1) e) (a : Fin r) :
    e * cnt w i d a = d * cnt w (i+1) e a := by
  let A := e * cnt w i d a
  let C := d * cnt w (i+1) e a
  let B := d * e
  let n := 2*(k*B)+B+1
  have ha : A ≤ B := by
    unfold A B
    rw [Nat.mul_comm d e]
    exact Nat.mul_le_mul_left _ (leLen w _ _ _)
  have hc : C ≤ B := Nat.mul_le_mul_left _ (leLen w _ _ _)
  have H := discrepancy w hw a A B ha (1+n) i d hd dk h (by unfold A B; ring)
  have G := discrepancy w hw a C B hc n (i+1) e he ek g (by unfold C B; ring)
  rw [join, Nat.cast_one, Nat.add_mul, Nat.add_mul, one_mul] at H
  have h1 : cnt w i 1 a * B ≤ B := by simpa using Nat.mul_le_mul_right B (leLen w i 1 a)
  change A = C
  rcases lt_trichotomy A C with hlt|hlt|hlt
  · have ht := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at ht
    omega
  · exact hlt
  · have ht := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at ht
    omega

lemma common (hw : Small w k) {i j : ℤ} {d e : ℕ}
    (hd : 0 < d) (dk : d < k) (h : Runs w k i d)
    (he : 0 < e) (ek : e < k) (g : Runs w k j e) (a : Fin r) :
    e * cnt w i d a = d * cnt w j e a := by
  wlog hij : i ≤ j generalizing i j d e
  · exact (this he ek g hd dk h (by omega)).symm
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = i+n := ⟨(j-i).toNat,by omega⟩
  clear hij
  induction n generalizing e with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at g ⊢
    have t := mult w h e ek.le a
    rw [Nat.mul_comm e d,mult w g d dk.le] at t
    exact t.symm
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc] at g ⊢
    let j := i + (n : ℤ)
    obtain ⟨f,hf,fk,u⟩ := hw j
    have h1 := ih hf fk u
    have h2 := slope hw hf fk u he ek g a
    apply Nat.mul_left_cancel hf
    calc
      _ = e * (f * cnt w i d a) := by ring
      _ = d * (e * cnt w j f a) := by rw [h1]; ring
      _ = _ := by rw [h2]; ring

def win (w : ℤ → Fin r) (k : ℕ) (i : ℤ) : Fin (k*k) → Fin r := fun t => w (i+t.val)

/-- The next k² letters determine their immediate predecessor. -/
lemma back (hw : Small w k) {i j : ℤ}
    (hw' : win w k (i+1) = win w k (j+1)) : w i = w j := by
  obtain ⟨d,hd,dk,h⟩ := hw i
  obtain ⟨e,he,ek,g⟩ := hw j
  have eq : cnt w i (e*d) (w i) = cnt w j (e*d) (w i) := by
    rw [mult w h e ek.le,Nat.mul_comm e d,mult w g d dk.le]
    exact common hw hd dk h he ek g _
  have hp : 0 < e*d := Nat.mul_pos he hd
  have hb := Nat.mul_le_mul ek.le dk.le
  have tail : cnt w (i+1) (e*d-1) (w i) = cnt w (j+1) (e*d-1) (w i) := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hx : w (i+1+t) = w (j+1+t) := congrFun hw' ⟨t,by omega⟩
    rw [hx]
  rw [show e*d = 1+(e*d-1) by omega,join,join,Nat.cast_one,tail] at eq
  by_contra hh
  have one (x : ℤ) : cnt w x 1 (w i) = if w x = w i then 1 else 0 := by
    simp only [cnt,Finset.range_one,Finset.sum_singleton,Nat.cast_zero,add_zero]
  simp [one, Ne.symm hh] at eq

end RightPowers

namespace RightPowers
variable {r k : ℕ} {w : ℤ → Fin r}

lemma past (hw : Small w k) {i j : ℤ} (h : win w k i = win w k j) (n : ℕ) :
    w (i-n) = w (j-n) := by
  have step {x y : ℤ} (he : win w k x = win w k y) : w (x-1) = w (y-1) :=
    back hw (by simpa using he)
  have eq : win w k (i-n) = win w k (j-n) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      funext t
      unfold win
      rw [Nat.cast_succ]
      by_cases ht : t.val = 0
      · rw [ht,Nat.cast_zero,add_zero,add_zero,← sub_sub,← sub_sub]
        exact step ih
      · have H := congrFun ih ⟨t.val-1,by omega⟩
        change w (i-n+((t.val-1 : ℕ) : ℤ)) = w (j-n+((t.val-1 : ℕ) : ℤ)) at H
        convert H using 2 <;> omega
  obtain ⟨d,hd,dk,_⟩ := hw i
  have hk : 0 < k := by omega
  have H := congrFun eq ⟨0,by positivity⟩
  simpa [win] using H

lemma periodic (hw : Small w k) : ∃ p : ℕ, 0 < p ∧ ∀ i : ℤ, w (i+p) = w i := by
  classical
  let get (x : Set.range (win w k)) := Classical.choose x.property
  let f (n : ℕ) (x : Set.range (win w k)) := w (get x - n)
  have hf (n : ℕ) (i : ℤ) : f n ⟨win w k i,i,rfl⟩ = w (i-n) := by
    exact past hw (Classical.choose_spec (show win w k i ∈ Set.range (win w k) from ⟨i,rfl⟩)) n
  obtain ⟨a,b,hab,h⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : a < b generalizing a b
  · exact this b a (Ne.symm hab) h.symm (by omega)
  refine ⟨b-a,by omega,fun i => ?_⟩
  have H := congrFun h ⟨win w k (i+b), i+b,rfl⟩
  rw [hf,hf] at H
  rw [show i + ((b-a : ℕ) : ℤ) = i + b - a by omega,H,add_sub_cancel_right]

end RightPowers

namespace RightPowers
variable {k : ℕ}

/-- A periodic right tail preceded by zeros has no global period. -/
def pulse (k : ℕ) (i : ℤ) : Fin 2 := if 0 ≤ i ∧ i % (k : ℤ) = 0 then 1 else 0

lemma nonper (k : ℕ) : ¬ ∃ p : ℕ, 0 < p ∧ ∀ i : ℤ, pulse k (i+p) = pulse k i := by
  rintro ⟨p,hp,h⟩
  have H := h (-(p : ℤ))
  simp [pulse] at H
  omega

lemma shiftPulse (hk : 0 < k) (s : ℤ) (hs : -(k : ℤ) < s) (j : ℕ) :
    pulse k (s+j*(k : ℤ)) = pulse k s := by
  unfold pulse
  rw [Int.add_mul_emod_self_right]
  by_cases h : 0 ≤ s
  · simp [h,add_nonneg h (show 0 ≤ (j : ℤ)*k by positivity)]
  · have hn : s % (k : ℤ) ≠ 0 := by
      have hd : (s + 1*(k : ℤ)) % k = s % k := Int.add_mul_emod_self_right s 1 k
      rw [one_mul, Int.emod_eq_of_lt (by omega) (by omega)] at hd
      omega
    simp [hn]

lemma upper (hk : 0 < k) (i : ℤ) :
    ∃ d, 0 < d ∧ d ≤ k ∧ Runs (pulse k) k i d := by
  by_cases hi : -(k : ℤ) < i
  · refine ⟨k,hk,le_rfl,?_⟩
    intro j _ a
    apply Finset.sum_congr rfl
    intro t _
    rw [add_right_comm i,shiftPulse hk (i+t) (by omega)]
  · refine ⟨1,by decide,hk,?_⟩
    intro j hj a
    have h1 : ¬0 ≤ i+j := by omega
    have h0 : ¬0 ≤ i := by omega
    simp only [cnt,Finset.range_one,Finset.sum_singleton,Nat.cast_zero,add_zero]
    simp [pulse,h0,h1]

end RightPowers

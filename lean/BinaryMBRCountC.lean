-- Conditional arithmetic only. No imported vector space or coding theory.
namespace BinaryMBR
set_option autoImplicit false

theorem cancelL (a b c : Nat) (h : a+b ≤ a+c) : b ≤ c := by
  apply Nat.le_of_not_gt
  intro h'
  exact Nat.not_lt_of_ge h (Nat.add_lt_add_left h' a)

theorem one_common_bit (d pair common : Nat)
    (cut : (d+1)+d ≤ pair) (shared : 1 ≤ common)
    (grass : pair + common = (d+1)+(d+1)) : common = 1 := by
  apply Nat.le_antisymm _ shared
  apply cancelL ((d+1)+d)
  have h := Nat.add_le_add_right cut common
  rw [grass] at h
  exact h

theorem parity (u v : Nat) : 2*u+1 ≠ 2*v := by
  intro e
  cases Nat.lt_or_ge u v with
  | inl h =>
    have h' := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ, ← e] at h'
    exact Nat.not_succ_le_self _ h'
  | inr h =>
    have h' := Nat.mul_le_mul_left 2 h
    rw [← e] at h'
    exact Nat.not_succ_le_self _ h'

theorem total (s : Nat) :
    (s+1)*(2*(s+1)) = s*(2*(s+1)+2)+2 := by
  rw [Nat.succ_mul, Nat.mul_add s (2*(s+1)) 2, Nat.mul_comm s 2,
      Nat.add_assoc, Nat.mul_succ 2 s]

-- s is the number of nonzero vectors of a spread member.
-- hplane counts nonzero points in a hyperplane avoiding the unique hole.
theorem spread_bound (m s holes : Nat) (hs : 2 ≤ s)
    (pack : s*m+holes+1 = (s+1)*(2*(s+1)))
    (plane : holes = 1 → ∃ u v, 2*u+1 = m+2*v) :
    m ≤ 2*(s+1)+1 := by
  rw [total] at pack
  have e := Nat.succ.inj pack
  apply Nat.le_of_not_gt
  intro tooMany
  have h : 2*(s+1)+2 ≤ m := tooMany
  have h' : m ≤ 2*(s+1)+2 := by
    apply Nat.le_of_not_gt
    intro hlarge
    have larger := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hlarge)
    rw [Nat.mul_succ] at larger
    have small : s*m ≤ s*(2*(s+1)+2)+1 := by
      rw [← e]
      exact Nat.le_add_right _ _
    have contra := cancelL _ _ _ (Nat.le_trans larger small)
    exact Nat.not_succ_le_self 1 (Nat.le_trans hs contra)
  have me := Nat.le_antisymm h' h
  rw [me] at e
  have one := Nat.le_antisymm (cancelL _ _ _ (Nat.le_of_eq e))
    (cancelL _ _ _ (Nat.le_of_eq e.symm))
  obtain ⟨u,v,hp⟩ := plane one
  rw [me, ← Nat.mul_succ 2 (s+1), ← Nat.mul_add] at hp
  exact parity u _ hp

theorem length_bound (t n m s holes : Nat) (ht : 2 ≤ t) (hn : n = m+t)
    (size : s+1 = 2^t)
    (pack : s*m+holes+1 = (s+1)*(2*(s+1)))
    (plane : holes = 1 → ∃ u v, 2*u+1 = m+2*v) :
    n ≤ 2^(t+1)+1+t := by
  have low : 4 ≤ s+1 := by
    rw [size]
    exact Nat.pow_le_pow_right (by exact Nat.succ_pos 1) ht
  have h := spread_bound m s holes (Nat.le_trans (Nat.le_succ 2)
    (Nat.le_of_succ_le_succ low)) pack plane
  rw [size, Nat.mul_comm 2, ← Nat.pow_succ] at h
  rw [hn]
  exact Nat.add_le_add_right h t

theorem numerical : ([2,3,4,5,6,7,8].map fun t : Nat => 2^(t+1)+1+t) =
    [11,20,37,70,135,264,521] := by rfl

end BinaryMBR

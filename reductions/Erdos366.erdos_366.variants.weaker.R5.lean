import FormalConjectures.ErdosProblems.«366»

-- Reduction Erdos366.erdos_366.variants.weaker.R5 of Erdős Problem 366 — weaker
-- Credit: @kmcooke22
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Cube-sided route: if n = x^3, then n + 1 = (x+1)(x^2 - x + 1), and the two
-- factors share only the possible prime 3 (gcd = gcd(x+1, 3)). So n+1 is
-- 3-full as soon as every prime factor p != 3 of either factor satisfies
-- p^3 | factor, and the prime 3 is handled by the single condition
-- 27 | (x+1)(x^2-x+1). H1 is that witness statement; H2 is the elementary
-- factor lemma that assembles it, stated for arbitrary A, B so it is
-- reusable (and provable as a follow-on step).

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R5

def H1 : Prop :=
  ∃ x : ℕ, 1 < x ∧
    (∀ p ∈ (x + 1).primeFactors, p ^ 3 ∣ x + 1 ∨ p = 3) ∧
    (∀ p ∈ (x ^ 2 - x + 1).primeFactors, p ^ 3 ∣ x ^ 2 - x + 1 ∨ p = 3) ∧
    (27 ∣ (x + 1) * (x ^ 2 - x + 1) ∨ 3 ∉ (x ^ 3 + 1).primeFactors)

def H2 : Prop :=
  ∀ A B : ℕ, (∀ p ∈ A.primeFactors, p ^ 3 ∣ A ∨ p = 3) →
    (∀ p ∈ B.primeFactors, p ^ 3 ∣ B ∨ p = 3) →
    (27 ∣ A * B ∨ 3 ∉ (A * B).primeFactors) → Nat.Full 3 (A * B)

theorem main : H1 → H2 → type_of% @Erdos366.erdos_366.variants.weaker := by
  intro h1 h2
  obtain ⟨x, hx, hA, hB, h3⟩ := h1
  refine ⟨x ^ 3, by positivity, ?_, ?_⟩
  · -- x^3 is 3-full: p | x^3 -> p | x -> p^3 | x^3
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpprime, hpdvd, _⟩ := hp
    have hpx : p ∣ x := hpprime.dvd_of_dvd_pow hpdvd
    exact pow_dvd_pow_of_dvd hpx 3
  · -- x^3 + 1 = (x+1)(x^2-x+1) is 3-full by H2
    have hfact : x ^ 3 + 1 = (x + 1) * (x ^ 2 - x + 1) := by
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      have hsub : (y + 1) ^ 2 - (y + 1) + 1 = y ^ 2 + y + 1 := by
        have e : (y + 1) * (y + 1) = y * y + 2 * y + 1 := by ring
        simp only [pow_two]
        rw [e]
        omega
      rw [hsub]
      ring
    rw [hfact]
    exact h2 _ _ hA hB (by rwa [hfact] at h3)

end OMA.R_Erdos366_erdos_366_variants_weaker_R5

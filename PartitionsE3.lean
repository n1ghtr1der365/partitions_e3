module

public import PartitionsE3.Defs
public import PartitionsE3.Lemma1
public import PartitionsE3.Lemma2
public import PartitionsE3.Lemma3
public import PartitionsE3.Lemma4
public import PartitionsE3.FiniteMid
public import PartitionsE3.FiniteSmall

@[expose] public section

/-!
# Partitions and Elementary Symmetric Polynomials: $o_3(n) \ge d_3(n)$ for all $n \ge 21$

Exports the complete, self-contained Lean 4 proof of Conjecture 1(ii) of Ballantine, Beck, and
Merca (`arXiv:2408.13346`): for every integer $n \ge 21$, `distinctCount 3 n ≤ oddCount 3 n`
(`Arxiv2408_13346.oddCount_three_ge_distinctCount_three`), combining:
- `21 ≤ n < 80`: factored Kronecker bound over $S_{11} \cup T_{10}$ plus 1,170 odd witnesses
  (`PartitionsE3.FiniteSmall` + `PartitionsE3.FiniteSmallCheck`),
- `80 ≤ n < 12600`: Kronecker product-tree verification in base $2^{351}$
  (`PartitionsE3.FiniteMid` + `PartitionsE3.FiniteMidCheck`),
- `12600 ≤ n`: elementary 2-block lower bound on $D(n-2)$ and Abel summation over $S_{10}$
  (`PartitionsE3.Lemma1`–`PartitionsE3.Lemma4`).
-/

namespace Arxiv2408_13346

/-- **Conjecture 1(ii) of Ballantine, Beck, and Merca (`arXiv:2408.13346`).**
For every integer $n \ge 21$, $o_3(n) \ge d_3(n)$. -/
theorem oddCount_three_ge_distinctCount_three {n : ℕ} (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  by_cases h80 : n < 80
  · exact oddCount_three_ge_distinctCount_three_of_21_lt_80 hn h80
  · by_cases h12600 : n < 12600
    · exact oddCount_three_ge_distinctCount_three_of_80_lt_12600 (by omega) h12600
    · exact oddCount_three_ge_distinctCount_three_of_ge_12600 (by omega)

end Arxiv2408_13346

# Proof of Ballantine–Beck–Merca Conjecture 1(ii) ($o_3(n) \ge d_3(n)$ for all $n \ge 21$)

**Target:** Conjecture 1(ii) of C. Ballantine, G. Beck, and M. Merca, *Partitions and elementary symmetric polynomials — an experimental approach*, [`arXiv:2408.13346`](https://arxiv.org/abs/2408.13346) (2024); formalized as `Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three` in `google-deepmind/formal-conjectures`.

**Status:** Complete elementary proof and **full Lean 4 formalization for all $n \ge 21$** (`PartitionsE3/`, `Solution.lean`: zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only). An independent Python script [`src/verify_proof.py`](src/verify_proof.py) also cross-checks the finite range $21 \le n \le 100\,000$ in exact integer arithmetic. Zero analytic number theory or Hardy–Ramanujan asymptotics are used.

---

## Definitions and Main Theorem

For a partition $\lambda \in \mathcal{P}(n)$ of a positive integer $n$, let $\mathrm{pre}_3(\lambda)$ denote the multiset of all $\binom{\ell(\lambda)}{3}$ products of $3$ parts of $\lambda$ chosen from distinct positions. Define:
$$
o_3(n) = \bigl|\bigl\{ m : \exists \lambda \in \mathcal{P}(n),\; \mathrm{pre}_3(\lambda) = m \text{ and every element of } m \text{ is odd} \bigr\}\bigr|,
$$
$$
d_3(n) = \bigl|\bigl\{ m : \exists \lambda \in \mathcal{P}(n),\; \mathrm{pre}_3(\lambda) = m \text{ and } m \text{ has no repeated elements} \bigr\}\bigr|.
$$

Let $\mathcal{O}(n)$ and $\mathcal{D}(n)$ denote the sets of partitions of $n$ into odd parts and into distinct parts, respectively, and let $D(n) = |\mathcal{D}(n)| = |\mathcal{O}(n)|$ (by Euler's partition theorem). Let $p_3(n)$ be the number of partitions of $n$ into exactly $3$ positive parts.

> **Theorem.** For every integer $n \ge 21$, $o_3(n) \ge d_3(n)$.

---

## Proof

### Lemma 1 (Injective lower bound on $o_3(n)$)
*For every $n \ge 3$, $o_3(n) \ge 1 + D(n - 2)$.*

**Proof.**
Let $\mathcal{O}_{\ge 2}(n) \subseteq \mathcal{O}(n)$ be the set of partitions of $n$ into odd parts containing at least two parts equal to $1$.
1. The trivial partition $(n)$ has $\mathrm{pre}_3((n)) = \emptyset$, whose elements are vacuously odd.
2. Every $\lambda \in \mathcal{O}_{\ge 2}(n)$ has at least two $1$s and sum $n \ge 3$, so $\ell(\lambda) \ge 3$ and hence $\mathrm{pre}_3(\lambda) \neq \emptyset$. Since all parts of $\lambda$ are odd, all elements of $\mathrm{pre}_3(\lambda)$ are odd.
3. **$\mathrm{pre}_3$ is injective on $\mathcal{O}_{\ge 2}(n)$:** Suppose $\lambda, \mu \in \mathcal{O}_{\ge 2}(n)$ satisfy $\mathrm{pre}_3(\lambda) = \mathrm{pre}_3(\mu)$. Let $c_\lambda, c_\mu \ge 2$ be the multiplicities of $1$ in $\lambda$ and $\mu$. Since $a b d = 1 \iff a = b = d = 1$ for positive integers, the multiplicity of $1$ in $\mathrm{pre}_3(\lambda)$ is $\binom{c_\lambda}{3}$. Because $c \mapsto \binom{c}{3}$ is strictly increasing on $c \ge 2$ ($\binom{c+1}{3} - \binom{c}{3} = \binom{c}{2} \ge 1$), we obtain $c_\lambda = c_\mu =: c \ge 2$.

   Now suppose for contradiction that $\lambda \neq \mu$, and let $m > 1$ be the smallest integer whose multiplicity in $\lambda$ differs from its multiplicity in $\mu$. Any $3$-element sub-multiset $\{a, b, d\} \subseteq \lambda$ with product $a b d = m$ falls into one of two disjoint types:
   - *Type A:* two parts equal to $1$ and one part equal to $m$. There are $\binom{c}{2} \operatorname{mult}_\lambda(m)$ such triples.
   - *Type B:* at least two parts strictly greater than $1$. Then every part of the triple must be strictly less than $m$ (for if one part were $\ge m$ and another $\ge 2$, the product would be $\ge 2m > m$).

   By minimality of $m$, $\lambda$ and $\mu$ have identical multiplicities for every integer $< m$, so they have the same number of Type B triples with product $m$. Subtracting the equal Type B counts from $\operatorname{mult}_{\mathrm{pre}_3(\lambda)}(m) = \operatorname{mult}_{\mathrm{pre}_3(\mu)}(m)$ yields
   $$
   \binom{c}{2} \operatorname{mult}_\lambda(m) = \binom{c}{2} \operatorname{mult}_\mu(m).
   $$
   Since $c \ge 2$, $\binom{c}{2} \ge 1$, so $\operatorname{mult}_\lambda(m) = \operatorname{mult}_\mu(m)$, a contradiction.

4. Deleting two $1$s gives a bijection $\mathcal{O}_{\ge 2}(n) \xrightarrow{\sim} \mathcal{O}(n - 2)$, so $|\mathcal{O}_{\ge 2}(n)| = |\mathcal{O}(n - 2)| = D(n - 2)$ by Euler's partition theorem. Together with $\emptyset$, $o_3(n) \ge 1 + D(n - 2)$. $\blacksquare$

---

### Lemma 2 (Forbidden-4-tuple upper bound on $d_3(n)$)
Let $S = \{1, 2, 3, 4, 5, 6, 8, 9, 10, 12\}$ ($\Sigma(S) = 60$). Call a subset $A \subseteq S$ *good* if $A$ contains no four distinct elements $a, b, c, d$ with $a b = c d$. Let
$$
G_S(m) = [q^m] \prod_{k \in \mathbb{N}_{>0} \setminus S} (1 + q^k), \qquad
R_S(n) = \sum_{\substack{B \subseteq S \\ B \text{ good}}} G_S(n - \Sigma(B)),
$$
with the convention $G_S(k) = 0$ for $k < 0$.

*For every $n \ge 40$, $d_3(n) \le 1 + p_3(n) + R_S(n)$.*

**Proof.**
Let $\lambda \in \mathcal{P}(n)$ be any partition such that $\mathrm{pre}_3(\lambda)$ has distinct elements (`Nodup`).
- If $\ell(\lambda) \le 2$, then $\mathrm{pre}_3(\lambda) = \emptyset$ ($1$ multiset).
- If $\ell(\lambda) = 3$, there are at most $p_3(n)$ such partitions (and $p_3(n) \le \lfloor n^2 / 12 \rfloor + n$).
- If $\ell(\lambda) \ge 4$, all parts of $\lambda$ must be distinct (i.e., $\lambda \in \mathcal{D}(n)$): if a part $x$ occurred twice, choosing any two other parts $y, z$ would produce two distinct $3$-subsets with the same product $x y z$.
- Moreover, $\lambda \cap S$ must be good: if $\lambda \cap S$ contained four distinct elements $\{a, b, c, d\}$ with $a b = c d$, then since $a + b + c + d \le 12 + 10 + 9 + 8 = 39 < 40 \le n$, $\lambda$ must contain a fifth part $x \notin \{a, b, c, d\}$, giving two distinct $3$-subsets $\{a, b, x\}$ and $\{c, d, x\}$ with equal product $a b x = c d x$, contradicting `Nodup`.

Since every $\lambda \in \mathcal{D}(n)$ decomposes uniquely into $B = \lambda \cap S$ and $\lambda \setminus S$, the number of $\lambda \in \mathcal{D}(n)$ with $\lambda \cap S$ good is exactly $R_S(n)$. $\blacksquare$

---

### Lemma 3 (Monotonicity of $G_S$ and subset matching on $S$)
1. $G_S(m) \le G_S(m + 1)$ for all $m \ge 19$, and $G_S(k) \le G_S(m)$ for all $0 \le k \le m$ whenever $m \ge 20$.
2. For every $n \ge 82$,
   $$
   D(n - 2) - R_S(n) \ge \frac{430}{1024} D(n - 50) - \frac{38}{887} D(n + 42).
   $$

**Proof.**
1. The only positive integers outside $S$ that are $\le 12$ are $7$ and $11$, whose sum is $18$. Thus any partition of $m \ge 19$ into distinct parts outside $S$ is nonempty and has largest part $\lambda_{\max} \ge 13$. Replacing $\lambda_{\max}$ by $\lambda_{\max} + 1 \ge 14 \notin S$ gives an injection from the partitions counted by $G_S(m)$ into those counted by $G_S(m + 1)$, proving $G_S(m) \le G_S(m + 1)$ for all $m \ge 19$. Direct evaluation gives $G_S(k) \le 2$ for $0 \le k \le 19$ and $G_S(20) = 2$, so $G_S(k) \le G_S(m)$ for all $0 \le k \le m$ when $m \ge 20$.
2. Among the $2^{10} = 1024$ subsets of $S$, exactly $585$ are good. We have
   $$
   D(n - 2) = \sum_{A \subseteq S} G_S(n - 2 - \Sigma(A)), \qquad
   R_S(n) = \sum_{\substack{B \subseteq S \\ B \text{ good}}} G_S(n - \Sigma(B)).
   $$
   *Separate expository / Python-verified greedy-matching argument (used in [`src/verify_proof.py`](src/verify_proof.py)):* By an explicit greedy matching, $547$ of the $585$ good subsets $B$ can be injected into distinct subsets $A \subseteq S$ satisfying $\Sigma(A) + 2 \le \Sigma(B)$. For $n \ge 82$, $n - 2 - \Sigma(A) \ge 20$, so $G_S(n - 2 - \Sigma(A)) \ge G_S(n - \Sigma(B))$ by part (1).

   *(Note on the Lean 4 formalization: [`PartitionsE3/Lemma3.lean`](PartitionsE3/Lemma3.lean) does not depend on this greedy matching or on Python; instead, it proves the exact same bound for $n \ge 110$ directly inside the Lean 4 kernel via Abel summation over the subset-sum histogram of subsets of $S$ avoiding the $17$ equal-pair-product quadruples, with the finite prefix-sum inequalities checked by `decide +kernel`.)*

   This leaves $38$ unmatched good subsets (each contributing $G_S(n - \Sigma(B)) \le G_S(n)$) and $477$ leftover subsets $A \subseteq S$, of which exactly $430$ satisfy $\Sigma(A) \le 48$ (each contributing $G_S(n - 2 - \Sigma(A)) \ge G_S(n - 50)$ for $n \ge 70$). Hence for $n \ge 82$:
   $$
   D(n - 2) - R_S(n) \ge 430\, G_S(n - 50) - 38\, G_S(n).
   $$
   Finally, by part (1), for $n \ge 70$:
   - $D(n - 50) = \sum_{A \subseteq S} G_S(n - 50 - \Sigma(A)) \le 1024\, G_S(n - 50)$, so $G_S(n - 50) \ge \frac{1}{1024} D(n - 50)$.
   - Exactly $887$ subsets $A \subseteq S$ satisfy $\Sigma(A) \le 42$, so $D(n + 42) \ge \sum_{\Sigma(A) \le 42} G_S(n + 42 - \Sigma(A)) \ge 887\, G_S(n)$, hence $G_S(n) \le \frac{1}{887} D(n + 42)$.

   Substituting both bounds yields the claim. $\blacksquare$

---

### Lemma 4 (Elementary growth-rate bound on $D(m)$)
*For every integer $m \ge 99\,102$,*
$$
D(m - 1) \ge \frac{43}{44}\, D(m) \qquad \text{and} \qquad D(m) \ge 150\, m^2.
$$

**Proof.**
1. **Elementary lower bound on $D(m)$:** For any integer $t \ge 1$ with $\frac{5t^2 + t}{2} \le m$, every $t$-element subset of $\{1, 2, \dots, 3t\}$ has sum at most $\sum_{i=2t+1}^{3t} i = \frac{5t^2 + t}{2} \le m$. Since $D(k)$ is non-decreasing for $k \ge 0$ (adding $1$ to the largest part injects $\mathcal{D}(k) \hookrightarrow \mathcal{D}(k+1)$ for $k \ge 1$, and $D(0) = D(1) = 1$),
   $$
   \binom{3t}{t} \le \sum_{k=0}^{m} D(k) \le (m + 1)\, D(m) \implies D(m) \ge \frac{\binom{3t}{t}}{m + 1}.
   $$

2. **Power-of-2 injection for $D(m) - D(m - 1)$:** Deleting one part equal to $1$ identifies $\mathcal{O}(m - 1)$ with the odd-part partitions of $m$ containing $1$, so $D(m) - D(m - 1) = |\mathcal{O}_{\text{no } 1}(m)|$. For $\lambda \in \mathcal{O}_{\text{no } 1}(m)$, write its distinct parts as $3 \le y_1 < \dots < y_r$ with multiplicities $m_1, \dots, m_r \ge 1$, set $e_i = \lfloor \log_2 m_i \rfloor + 1 \ge 1$ (so $2^{e_i - 1} \le m_i < 2^{e_i}$), and define $w(\lambda) = \sum_{i=1}^r e_i$.

   For each $i \in \{1, \dots, r\}$ and each $a \in \{0, \dots, e_i - 1\}$, we have $2^a \le m_i$, and replacing $2^a$ copies of $y_i$ by $2^a y_i$ copies of $1$ defines a map $(\lambda, i, a) \mapsto \mu \in \mathcal{O}(m)$. This map is **injective**: since $\lambda$ contains no $1$s and $y_i$ is odd, $\operatorname{mult}_\mu(1) = 2^a y_i$ uniquely determines $a = v_2(\operatorname{mult}_\mu(1))$ and $y_i = \operatorname{mult}_\mu(1) / 2^a$, and hence $\lambda$. Therefore,
   $$
   \bigl|\{\lambda \in \mathcal{O}_{\text{no } 1}(m) : w(\lambda) \ge 45\}\bigr| \le \frac{1}{45}\, D(m).
   $$

3. **Counting $w(\lambda) \le 44$:** For each $r \in \{1, \dots, 44\}$, the number of tuples $(e_1, \dots, e_r) \in \mathbb{Z}_{\ge 1}^r$ with $\sum e_i \le 44$ is $\binom{44}{r}$. For each such tuple, there are $\prod_{i=1}^r 2^{e_i - 1} \le 2^{44 - r}$ choices of $(m_1, \dots, m_r)$. Given $(m_1, \dots, m_r)$, choosing $r - 1$ distinct odd parts $3 \le y_1 < \dots < y_{r-1} \le m$ (at most $\binom{\lfloor m/2 \rfloor}{r-1} \le \frac{(m/2)^{r-1}}{(r-1)!}$ choices) uniquely determines $y_r = (m - \sum_{i<r} m_i y_i) / m_r$. Thus
   $$
   \bigl|\{\lambda \in \mathcal{O}_{\text{no } 1}(m) : w(\lambda) \le 44\}\bigr|
   \le E(m) := \sum_{r=1}^{44} \binom{44}{r} 2^{44 - r} \frac{(m / 2)^{r - 1}}{(r - 1)!}.
   $$

4. **Induction for $10^6 (m + 1) E(m) \le \binom{3t}{t}$:** Let $t = t(m)$ be the largest integer with $\frac{5t^2 + t}{2} \le m$. For $m \ge 99\,102$, we have $t \ge 199$ and $m \le m_{\max}(t) := \frac{5t^2 + 11t + 4}{2}$. We prove by induction on $t \ge 199$ that
   $$
   10^6 \bigl(m_{\max}(t) + 1\bigr)\, E\bigl(m_{\max}(t)\bigr) \le \binom{3t}{t}.
   $$
   - *Base case ($t = 199$, $m_{\max}(199) = 100\,099$):* Verified in exact integer arithmetic (ratio $> 1.76 \times 10^3$).
   - *Inductive step ($t \to t + 1$):* The RHS multiplies by $\frac{(3t+3)(3t+2)(3t+1)}{(t+1)(2t+2)(2t+1)} = \frac{27t^2 + 27t + 6}{4t^2 + 6t + 2} > 6$ (since $3t^2 - 9t - 6 > 0$ for $t \ge 4$). Because $(x + 1) E(x)$ is a polynomial of degree $44$ with positive coefficients, the LHS multiplies by at most $\bigl(\frac{m_{\max}(t+1) + 1}{m_{\max}(t) + 1}\bigr)^{44}$. For $t \ge 199$,
     $$
     \frac{m_{\max}(t+1) + 1}{m_{\max}(t) + 1} = \frac{5t^2 + 21t + 22}{5t^2 + 11t + 6} \le \frac{1011}{1000}
     \quad (\text{since } 55t^2 - 9879t - 15934 \ge 196\,200 > 0),
     $$
     and $(1011 / 1000)^{44} < 6$, completing the induction.

   Hence $E(m) \le 10^{-6} D(m)$ for all $m \ge 99\,102$, so
   $$
   D(m) - D(m - 1) \le \left(\frac{1}{45} + 10^{-6}\right) D(m) \le \frac{1}{44} D(m) \implies D(m - 1) \ge \frac{43}{44} D(m),
   $$
   and from the $r = 3$ term of $E(m)$ alone, $D(m) \ge 10^6 E(m) \ge 10^6 \binom{44}{3} 2^{41} \frac{m^2}{8} > 150 m^2$. $\blacksquare$

---

### Completion of the Main Theorem (Full Lean 4 Proof for All $n \ge 21$)

The Lean 4 formalization (`Arxiv2408_13346.oddCount_three_ge_distinctCount_three`) proves $d_3(n) \le o_3(n)$ for every $n \ge 21$ inside the Lean 4 kernel across three complementary ranges:

- **Range 1 ($n \ge 12\,600$, [`PartitionsE3/Lemma4.lean`](PartitionsE3/Lemma4.lean)):** Strengthens the elementary lower bound in Lemma 4 using a 2-block construction $2^{7t - 1}\binom{7t}{t} \le (m + 1) D(m)$ (for $103t^2 + 9t \le 4m$) and a weighted stars-and-bars bound on $w(\lambda) \le 44$ (with $m_i$-cancellation). Induction from $t = 22$ ($m \ge 12\,513$) proves $43 D(m) \le 44 D(m - 1)$ and $150 m^2 \le D(m)$ for all $m \ge 12\,513$. Iterating the ratio bound across $92$ steps from $n - 50$ to $n + 42$ closes **$d_3(n) \le o_3(n)$ for all $n \ge 12\,600$** (the earlier $n \ge 100\,000$ theorem is retained as a 1-line corollary).

- **Range 2 ($80 \le n < 12\,600$, [`PartitionsE3/FiniteMidCheck.lean`](PartitionsE3/FiniteMidCheck.lean), [`PartitionsE3/FiniteMid.lean`](PartitionsE3/FiniteMid.lean)):** Proves $D(12\,600) < 2^{350}$ via an elementary 20-block Markov bound at $x = 127/128$, packs the generating-function coefficients of $G_S$, $D$, and $R_S$ up to $N = 12\,600$ into single `Nat` integers in base $2^{370}$ using Kronecker substitution, 10-band Newton-identity compression for $k > 1145$, and a shift-and-add loop with bitwise truncation for $13 \le k \le 1145$, and checks $12\,D(n - 2) \ge n^2 + 12n + 12\,R_S(n)$ for all $80 \le n < 12\,600$ via a closed-form quadratic generating function and a single bitwise subtraction inside the Lean 4 kernel (`decide +kernel`), with a full algebraic soundness bridge to Lemmas 1 and 2.

- **Range 3 ($21 \le n < 80$, [`PartitionsE3/FiniteSmallCheck.lean`](PartitionsE3/FiniteSmallCheck.lean), [`PartitionsE3/FiniteSmall.lean`](PartitionsE3/FiniteSmall.lean)):** Extends the forbidden-quadruple filter to $S_{11} = \{1,\dots,10,12\}$ together with forbidden singletons in $T_{10} = \{14,15,16,18,20,21,24,27,28,30\}$, packed in base $2^{26}$ (with $D(80) < 2^{26}$ proved via a 16-block Markov bound at $x = 9/10$). Subtracting $D_{\le 3}(n)$ closes $49 \le n < 80$ directly against $1 + D(n - 2)$. For $21 \le n \le 48$, $1\,170$ explicit odd-part partitions are checked in-kernel (`decide +kernel`) to be strictly sorted by $\mathrm{pre}_3$ and disjoint from $\mathcal{O}_{\ge 2}(n)$ via a unified minimum-part sum inequality, closing all remaining cases $21 \le n \le 48$.

*(Independent Python cross-check: [`src/verify_proof.py`](src/verify_proof.py) also independently verifies the 1-block $n \ge 100\,000$ constants, the recurrence-based bound on $80 \le n \le 100\,000$, and exact enumeration on $21 \le n \le 79$.)* $\blacksquare$

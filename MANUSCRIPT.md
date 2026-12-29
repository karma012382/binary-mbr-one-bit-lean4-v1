# Binary MBR codes with one bit per helper
### Length bounds and symmetry at nine nodes

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

Version 1.0.0 | 29 December 2026

**Abstract.** We study linear minimum-bandwidth regenerating codes over the binary field with all surviving nodes helping. With $c=n-k$, every choice of $c-2$ vertices yields a partial spread. This gives $n\le 2^{c-1}+c-1$ for $c\ge4$. At $c=4$ we construct an eight-node code on the projective line over $\mathbb F_7$. Its triangle spans prevent extension even if the new node breaks symmetry. We also exclude specified permutation actions at nine nodes.

## 1  From repair to an edge code

Tian [6, Theorem 1] characterizes the closed normalized linear region over all finite fields and file sizes for fixed $n>d\ge k\ge2$. A point of that region leaves a separate question of realization over a prescribed alphabet. We fix both the alphabet and the packet size. Lin and Chung [4] and Krishnan and Kumar [5] give small-field constructions for repair by transfer. Lemma 2 below is the structure theorem of Rashmi, Shah, Kumar and Ramchandran [3, Lemma 3 and Theorem 4] for $d=n-1$, combined with the change of basis in [5, Lemma V.2 and Theorem V.3]. We include its short proof for the binary case.

**Definition 1 (binary scalar MBR).** Let $1\le k<n$, $d=n-1$, $\alpha=n-1$ and $\beta=1$. In the dual $E$ of the binary file space, node $i$ stores $n-1$ forms spanning $W_i$. Any $k$ nodes span $E$. To repair node $i$, each $j\ne i$ supplies one form in $W_j$ and their span contains $W_i$. Write $b(s)=s(s-1)/2$. The file dimension at minimum bandwidth is

$$
B=k(n-1)-b(k)=b(n)-b(c).
$$

**Lemma 2 (edge coordinates).** If $k\ge2$, the two packets on any pair coincide and span the intersection of its node spaces. After a separate change of basis at each node, repair consists of transferring stored bits.

**Proof.** Order any $k$ collectors. Modulo the first $r-1$ spaces, the next contributes at most $n-r$ dimensions since only that many helper packets remain. The sum of the bounds is $B$. Every step is sharp in every order. Placing any pair first gives individual dimension $n-1$ and joint dimension $2n-3$. Thus the intersection is a line. The $n-1$ incoming packets form a basis of the repaired space, so both directions use the unique nonzero form on the line. Use these incident forms as the new basis at each node. $\square$

For $k=1$ all spaces equal $E$. When $n>2$ neither a line intersection nor equality of the prescribed packets is forced. Indeed, at each recipient one may independently prescribe an ordered basis of incoming packets, since every helper spans $E$. Transfer still exists after rebasing. Set $p_0=0$ and let the other $p_i$ form a basis. At each vertex the forms $p_i+p_j$ for $j\ne i$ form a basis, as is seen by retaining the edge to vertex zero and adding it to the other incident forms.

## 2  A partial spread at every anchor

For $k\ge 2$, using the bases above, let $G$ have the edge forms as columns, one per unordered pair, and take a full row rank parity check $H$ for its row space. Write $h_{ij}$ for a column of $H$ and $D(U)$ for the edges inside $U$. All ranks below are binary.

**Lemma 3 (clique criterion).** The code property in edge coordinates is equivalent to the following condition on a matrix with $b(c)$ rows.

$$
(h_e)_{e\in D(U)}\text{ is a basis for every }U\subseteq V,\quad |U|=c.
$$

**Proof.** The collectors outside $U$ miss exactly $D(U)$. Failure of recovery means a nonzero word of $\ker H$ is supported there, precisely a dependence among the indicated columns. Conversely the condition implies full row rank. Encode by a basis of $\ker H$ and store each edge bit at both ends. The $B$ visible edges of every collector set give independent coordinates. Each star lies in such a set and its bits can be copied from the other endpoints. $\square$

**Theorem 4 (length bound).** For $c\ge4$ every code of Definition 1 satisfies

$$
n\le 2^{c-1}+c-1.
$$

**Proof.** If $k=1$ then $n=c+1$ and the bound holds. Let $k\ge 2$. Put $t=c-2$ and fix any $t$-set $A$. Quotient the check space by the span of $D(A)$. These columns belong to a basis by Lemma 3. The quotient has dimension $b(t+2)-b(t)=2t+1$. For each $x$ outside $A$ let $U_x$ be spanned by the images of the $t$ edges from $x$ into $A$. For every distinct pair $x,y$ outside $A$, deleting the anchor columns from the basis on $A\cup\{x,y\}$ gives a quotient basis. Hence

$$
\dim U_x=t,\qquad U_x\cap U_y=0,\qquad \bar h_{xy}\notin U_x+U_y.
$$

The same $U_x$ works for every partner $y$. Thus the collection is a partial spread with $m=n-t$ members. The extremal bound is due to Beutelspacher [1, Theorem 4.1], as recorded by Honold, Kiermaier and Kurz [2, Corollary 1]. Here is a direct proof of the required inequality. Put $a=2^t$. Counting nonzero vectors gives

$$
m(a-1)\le 2a^2-1=(2a+2)(a-1)+1.
$$

Since $a-1>1$, at most $2a+2$ members fit. Equality would leave a single nonzero hole. Choose a hyperplane missing that hole. It has $a^2-1$ nonzero vectors, partitioned into $2a+2$ pieces of sizes $a-1$ or $a/2-1$. Both sizes are odd since $t\ge2$. Their sum is even, a contradiction. Thus $m\le2a+1$, proving the bound. $\square$

For $c=2$ a single parity check works for every $n$, as in the example of [3].

## 3  Eight vertices

**Proposition 5 (the boundary case).** For $c=3$ the maximum length is eight.

**Proof.** If $k=1$ then $n=c+1$ and the bound holds. Let $k\ge 2$. For $t=1$ the quotient in Theorem 4 has seven lines. This gives $n\le8$ and the parity argument no longer applies. Label the eight vertices by $\mathbb F_8$ and put $h_{uv}=(u+v)^{-1}$. Triangle columns are nonzero and distinct. If their sum vanished, $z=(u+v)/(v+w)$ would satisfy $z^2+z+1=0$. The multiplicative group has order seven, so it contains no element of order three. Apply Lemma 3. $\square$

**Construction 6.** Now take $c=4$. Label the vertices by $\mathrm{PG}(1,7)=\mathbb F_7\cup\{\infty\}$. These labels specify the points, with no assumption of projective invariance. Write $\mathbb F_8=\mathbb F_2[a]/(a^3+a+1)$, encoding a polynomial by the bits of its coefficients in increasing degree. Encode $(x,y)$ by $x+8y$ using the integer labels. With $A(x,y)=(ax,a^{-1}y)$ define

$$
h_{i,i+d}=A^iv_d\quad(d=1,2,3),\qquad h_{i,\infty}=A^iu,
$$

where $(v_1,v_2,v_3,u)=(9,17,20,58)$ and finite indices are taken modulo seven. Exactly one of the two orientations has difference in $\{1,2,3\}$.

**Theorem 7.** Construction 6 gives an $(n,k,d)=(8,4,7)$ code of file size 22. Its check matrix cannot be extended by one vertex at $c=4$, even with arbitrary new columns.

**Proof.** The list in Appendix A yields rank six on all 70 four-sets by binary elimination. Lemma 3 gives the code. For $0\le i<j<7$ form the subspace

$$
L_{ij}=\langle h_{ij},h_{i,\infty},h_{j,\infty}\rangle.
$$

Taking the seven nonempty subset sums of each triple gives all 63 nonzero six-bit vectors in the union. Appendix A supplies a short orbit check. A new edge $h_{\infty w}$ must be nonzero. Whichever value it takes, it lies in some $L_{ij}$. The four indicated columns already depend inside $\{i,j,\infty,w\}$, irrespective of the two remaining edges. $\square$

The choice of storage basis matters. In the generator of Appendix A, replace only the first bit of node zero by its sum with the second. This invertible change preserves linear repair. The new form has integer label $2502305$, absent from all other nodes. When node 1 fails, node zero must compute the shared bit because the former first bit is no longer stored there.

## 4  Sevenfold symmetry

**Definition 8.** A vertex automorphism permutes nodes and preserves the edge code under the induced permutation of pairs. A scalar automorphism permutes the edge coordinates preserving the code, with no incidence requirement. For $c=4$ any two edges lie in a four-set, so the check columns are distinct and nonzero. A coordinate permutation preserves $\ker H$ exactly when the permuted matrix has the same row space. It therefore determines a unique $L\in\mathrm{GL}_6(2)$ sending each column to its image. For a vertex permutation the action on pairs is faithful.

**Proposition 9.** Construction 6 has $|\mathrm{Aut}_{\mathrm{MBR}}|=7$ and $|\mathrm{Aut}_{\mathrm{scalar}}|=42$.

**Proof.** For each of the $8!$ vertex permutations the images of the first six columns determine $L$. Testing all remaining columns leaves just the seven finite translations. For the scalar group enumerate independent images in the column set $S$ of the same ordered basis. On every partial span require $x\in S$ if and only if $Lx\in S$. This is necessary at every depth and sufficient at depth six. The terminal count is 42 (Appendix A). $\square$

**Theorem 10.** Every eight-vertex solution at $c=4$ with a seven-cycle is equivalent to Construction 6 under vertex relabeling and a check basis change. No nine-vertex solution admits a seven-cycle.

**Proof.** Use the seven-cycle as translation by one and name its fixed point $\infty$. Its action on the check space has order seven. Over the binary field,

$$
X^7+1=(X+1)(X^3+X+1)(X^3+X^2+1).
$$

These distinct irreducibles give two kinds of moving blocks, multiplication by $a$ or $a^{-1}$ on $\mathbb F_8$. The six dimensions allow either two moving blocks or one with a three-dimensional fixed block. This gives the five rows in Appendix B. Each of four edge orbits has a seed as in Construction 6. Enumerating their possible values gives 42 normalized solutions, all with reciprocal blocks.

To identify them, apply simultaneous Frobenius powers $2^r$ on both factors and multiply vertex labels by $2^r$ for $r=0,1,2$. Optionally swap factors and negate finite labels. These operations intertwine the cyclic actions. Rescale the first component of the new $v_1$ to one and use all seven nonzero scales on the second factor. The resulting 42 seed tuples are distinct and exhaust the list. This orbit counts normalized presentations. Proposition 9 counts stabilizers.

A seven-cycle on nine points fixes two. Delete one fixed point and apply the classification. Restoring it would contradict Theorem 7. $\square$

## 5  Further exclusions at nine vertices

**Theorem 11.** At $c=4$, a nine-vertex solution admits neither a nine-cycle nor an eight-cycle. Its vertex group cannot contain the regular translation action of $C_3\times C_3$.

**Proof.** Let $L$ implement a nine-cycle on the check space, with labels increasing by one around the cycle. If $L^3=I$, the columns on $03$ and $36$ coincide. Otherwise the minimal polynomial divides $X^9+1$ but does not divide $X^3+1$. The remaining factor $X^6+X^3+1$ is irreducible since two has order six modulo nine. The dimension forces this to be the whole minimal polynomial. Applying it to $h_{03}$ gives a dependence on the triangle $0,3,6$.

For an eight-cycle the operator $N=I+L$ satisfies $N^8=0$. In dimension six, $N^6=0$. Expanding gives $I+L^2+L^4+L^6=0$. Applied to $h_{02}$ this is a dependence inside the four-set $\{0,2,4,6\}$.

Finally let translations act regularly on $\mathbb F_3^2$. Their commuting order-three operators diagonalize together over $\mathbb F_4$, since $X^3+1$ splits there with distinct roots. Frobenius pairs each nontrivial character with its inverse. Over the binary field this gives trivial summands and four types of two-dimensional summands indexed by their kernel lines.

Without a trivial summand, at most three kernel lines occur. For a nonzero $d$ on a missing line, $I+L_d+L_d^2=0$. Translating the edge from zero to $d$ then gives a dependent triangle. With at least four trivial dimensions, or with only one kernel type, a nonidentity translation fixes all columns, contradicting faithfulness.

There remain two trivial dimensions and two distinct kernel lines. Choose coordinates and a generator $\omega$ of $\mathbb F_4^\times$ so the translation $(i,j)$ acts by

$$
(f,X,Y)\longmapsto(f,\omega^iX,\omega^jY),\qquad f\in\mathbb F_2^2.
$$

Each of the four directions determines a nine-edge orbit. The three translates along a line are independent precisely when the seed has nonzero projections to both the fixed and moving parts of that translation. Indeed the moving triple sums to zero and any two of its members are independent when the moving projection is nonzero. The fixed projection then prevents the triple sum from vanishing. Appendix B enumerates all normalized choices meeting this condition. None passes all fourteen four-set tests. $\square$

**Open question.** The results give $8\le n_{\max}(4)\le11$. Any longer solution restricts to nine vertices by Lemma 3. Does a nine-vertex solution exist? Theorem 11 does not cover a permutation consisting of three disjoint three-cycles.

## Appendix A  Matrices and checks

Use lexicographic pair order with $\infty=7$. The following rows group the columns of $H$ by smaller endpoint, with the last four groups on a single line.

~~~text
 9  17  20  53  31  21  58
42  10  11  25  37  52
60  44  46  34  27
51  59  63  38    30  54  23    39  13    41
~~~

The first six columns form a basis. Expressing the last 22 in this basis gives a matrix $M$ with row-reduced check $[I_6\ M]$. The systematic generator $[M^\top\ I_{22}]$ begins with the six columns below, followed by $2^0,\ldots,2^{21}$.

~~~text
4101520  1620785  365945  2815971  1048079  4153205
~~~

All 132 entries of $GH^\top$ vanish. All 70 visible sets have rank 22 and each of the eight stars has rank seven. Removing any one column from the checks reduces the rank on 15 cliques. Removing it from the generator reduces the visible rank for 55 collectors.

**Orbit check for Theorem 7.** The nonzero vectors split under $A$ into the two punctured axes and seven orbits with fixed nonzero product $xy$. Each has size seven since $a$ generates the multiplicative group. The rows give the seven sums for $L_{0d}$, first the singletons, then pairs, then the triple. The last column lists the distinct nonzero products in that row.

~~~text
d    vectors                        products
1     9  58  52  51  61  14   7     1  5  6
2    17  58  27  43  10  33  48     2  4  5
3    20  58  38  46  50  28   8     3  5  7
~~~

The labels 7 and 8 meet opposite axes. The products exhaust the nonzero field elements. Translating the triples thus covers all nine orbits.

**Unique completion.** Hold the finite seven vertices fixed. In each old triangle quotient, the new incident columns assigned so far must be independent. At each step reject the union of the triangle spans translated by every subset sum of earlier assigned columns on that triangle. This excludes exactly the new dependencies. The prefix counts for lengths zero through seven are $1,8,32,48,14,1,1,1$. The unique star in order is $(58,52,27,38,23,13,41)$.

Using the first six columns gives prefix counts $1,28,462,2184,756,84,42$. A second basis, maximizing the number of column-set members in each new coset and breaking ties by least label, yields $1,28,294,840,252,42,42$. Comparing maps on all 64 vectors gives identical final sets.

## Appendix B  Finite enumeration

**Order seven.** For two moving blocks normalize a nonzero first component of $v_1$ to one, leaving the second component free. If the first component vanishes, scale the second to one. In a fixed block the general linear group is transitive on nonzero vectors, and the moving component must be nonzero. The first three rows use the ordered seeds $(1,y)$ with $y=0,\ldots,7$ followed by $(0,1)$. The last two use $(1,0),(1,1)$. Entries are completion counts. The block labels 2 and 5 denote $a$ and $a^{-1}$.

~~~text
blocks       completions by first seed
 2  5        0  6  6  6  6  6  6  6  0
 2  2        0  0  0  0  0  0  0  0  0
 5  5        0  0  0  0  0  0  0  0  0
 2  fixed    0  0
 5  fixed    0  0
~~~

For each next seed try every vector in every unused orbit of length seven, retaining all phases. On each four-set reject a dependence among already assigned edges. A later assignment cannot remove such a dependence. Four-sets come in ten orbits of size seven, since an invariant subset consists of whole vertex orbits. One representative per orbit suffices. The verifier also rechecks the 70 ranks and the 63-point cover for each survivor.

**Translations.** Use directions $(1,0),(0,1),(1,1),(1,2)$ in this order. A seed labels the edge from zero to its direction vector. Its translates give all nine edges in that direction since reversal changes the difference sign. For the first direction normalize $X=1$, and for the second normalize $Y=1$. These use independent scales. Each remaining fixed projection combines the two bits of $f$ with the other field component, giving 15 nonzero options.

For a diagonal direction the fixed projection is $f$, and the moving pair $(X,Y)$ has 15 nonzero choices. The two diagonal fixed projections are either equal or independent. One common basis change sends them to $(e_1,e_1)$ or $(e_1,e_2)$, respectively. Thus the list contains

$$
15\cdot15\cdot15\cdot30=101250
$$

tuples. No division by a stabilizer order is needed. A nonzero translation has cycles of length three, so it fixes no four-set. The 126 four-sets therefore give 14 orbits of size nine. For each tuple take the lexicographically least four-set in every orbit and compute the six-column rank. Zero tuples have rank six on all representatives.

## Appendix C  Scope of verification

The independent integer program `verify.py` constructs the columns from the seeds, checks the matrices, reconstructs the star, and performs both group counts and the finite searches. Its negative control toggles one bit of a check column before testing the clique ranks, parity equations and printed list.

Run the checks from the package directory in PowerShell or a POSIX shell.

~~~text
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
python -I -B -X utf8 check_lean.py
~~~

The Lean files use only the implicit prelude and local definitions. `BinaryMBRModel` defines syndrome tests by subset recursion on lists. The six-bit representation pads shorter columns by zeros. `BinaryMBRCode` contains 19 theorems. These include soundness of the tests, the two finite decoding statements, equality of shared edge bits, the displayed generator checks and the obstruction for every nonzero new column. The theorem `cannotExtend` permits arbitrary values for both remaining new edges.

`BinaryMBRCountC` contains seven arithmetic theorems. The general length implication has grade C, meaning conditional formalization. It assumes the size and packing identities and the hyperplane parity implication in the one-hole case. The passage from linear repair to those hypotheses is proved in Sections 1 and 2. The group classifications and completeness of the finite enumerations use the arguments in Sections 4 and 5 and Appendix B. They lie outside the Lean statements.

## References

[1] A. Beutelspacher. Partial spreads in finite projective spaces and partial designs. Mathematische Zeitschrift 145 (1975), 211-229. Theorem 4.1. DOI [10.1007/BF01215286](https://doi.org/10.1007/BF01215286).

[2] T. Honold, M. Kiermaier and S. Kurz. Partial spreads and vector space partitions. arXiv:[1611.06328](https://arxiv.org/abs/1611.06328) (2016), Corollary 1.

[3] K. V. Rashmi, N. B. Shah, P. V. Kumar and K. Ramchandran. Explicit construction of optimal exact regenerating codes for distributed storage. Allerton Conference (2009), 1243-1249. DOI [10.1109/ALLERTON.2009.5394538](https://doi.org/10.1109/ALLERTON.2009.5394538).

[4] S.-J. Lin and W.-H. Chung. Novel repair-by-transfer codes and systematic exact-MBR codes with lower complexities and smaller field sizes. arXiv:[1309.3752](https://arxiv.org/abs/1309.3752) (2013).

[5] M. N. Krishnan and P. V. Kumar. On MBR codes with replication. arXiv:[1601.08190](https://arxiv.org/abs/1601.08190) (2016).

[6] C. Tian. Exact storage-repair-bandwidth tradeoff for linear exact-repair regenerating codes. arXiv:[2612.41270](https://arxiv.org/abs/2612.41270) (2026), Theorem 1.

**Literature search.** On 29 December 2026 we checked arXiv, GitHub repositories and open pull requests, Zenodo and web indexes for binary MBR codes, repair by transfer and field-size bounds.

**AI Disclosure.** Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.

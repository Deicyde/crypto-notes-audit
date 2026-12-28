# The exact cardinal threshold for countable lists of linear values

Let $\mathbb F$ be a field, $V$ a finite-dimensional vector space over $\mathbb F$, and $\ell\colon V\to\mathbb F$ a linear functional. In particular the result applies over $\mathbb R$ and over $\mathbb C$, with complex-linear maps in the latter case. Let $\Sigma$ be a **finite nonempty** family of observations. Each observation $\sigma$ returns a finite tuple of linear measurements
$$
M_\sigma\colon V\longrightarrow\mathbb F^{r_\sigma}.
$$
A list rule assigns to each possible tuple $y$ a set $A_\sigma(y)\subseteq\mathbb F$ of at most countable size, allowing finite and empty sets. We ask whether there are fixed rules satisfying
$$
  \forall x\in V,\qquad
  \ell(x)\in\bigcup_{\sigma\in\Sigma} A_\sigma(M_\sigma x).
  \tag{1}
$$
The successful observation may depend on $x$. There is no regularity or effectiveness requirement on the rules. We use the axiom of choice, in particular for vector-space bases and well-orderings. Throughout, $\aleph_0$ is the countably infinite cardinal and $\aleph_{j+1}$ is the successor of $\aleph_j$.

## Criterion

If $\ell$ belongs to the row span of any one $M_\sigma$, that observation alone gives a singleton list by taking the corresponding linear combination. This includes $\ell=0$.

In every other case let $h$ be the least positive integer for which there exist $v_1,\ldots,v_h\in V$ satisfying
$$
  \ell(v_j)=1\quad(1\le j\le h),\qquad
  \forall \sigma\in\Sigma\ \exists j\le h,\quad M_\sigma v_j=0.
  \tag{2}
$$
Here and below the direction indices run from $1$ to $h$. This minimum exists. If $\ell$ vanishes on $\ker M_\sigma$, then $M_\sigma x\mapsto\ell(x)$ is a well-defined linear functional on the image, and extending it to the whole tuple space expresses $\ell$ in the row span. Otherwise choose a kernel vector on which $\ell$ is nonzero and divide it by its $\ell$-value. One such direction for each observation suffices, so $1\le h\le|\Sigma|$.

**Theorem.** In the case of (2), rules satisfying (1) exist exactly when
$$
   |\mathbb F|\ \le\ \aleph_{h-1}.
$$
The minimum in (2) is taken over directions in $V$ over the original field. No independence among the $v_j$ is required.

## A free tuple above the threshold

We use the elementary cardinal arithmetic fact $\kappa^2=\kappa$ for an infinite cardinal $\kappa$. To see it, suppose $\kappa$ is the least counterexample and identify it with its initial ordinal. Well-order the pairs of ordinals below $\kappa$ first by their maximum, then lexicographically. Every pair with maximum $\beta$ has all its predecessors in $(\beta+1)^2$, of cardinality strictly below $\kappa$ by finiteness or minimality. The order type is therefore at most $\kappa$, since otherwise the pair at position $\kappa$ would have $\kappa$ predecessors. The diagonal supplies the opposite inequality. Iteration gives the same cardinality for every positive finite power, and $\kappa\cdot\aleph_0=\kappa$ follows by inclusion.

For every integer $a\ge1$ and set $X$ with $|X|>\aleph_{a-1}$, suppose that for each $1\le j\le a$ we have a function $D_j$ assigning at most countably many elements of $X$ to every tuple of the other $a-1$ coordinates. There exists $t\in X^a$ with
$$
  t_j\notin D_j(t_{-j})\qquad(1\le j\le a),
$$
where $t_{-j}$ omits the $j$th entry.

For $a=1$ the only forbidden list, indexed by the empty tuple, is at most countable, so some element of $X$ avoids it. For $a\ge2$ take $Y\subseteq X$ of cardinality $\aleph_{a-1}$. The union of $D_a(u)$ over $u\in Y^{a-1}$ has size at most $\aleph_{a-1}$, since a positive finite power of an infinite cardinal and its product with $\aleph_0$ both equal that cardinal. Choose $t_a$ outside this union. For each $j<a$, fix the last input to $D_j$ at $t_a$, restrict the remaining inputs to $Y$, and intersect the output with $Y$. Apply the induction hypothesis on $Y$ to these $a-1$ functions, using $|Y|=\aleph_{a-1}>\aleph_{a-2}$. The first $a-1$ entries then avoid their original lists because they lie in $Y$, and the last entry avoids its list by construction.

**Necessity.** Choose witnesses to (2), and fix for each observation a single omitted index $j(\sigma)$ witnessing $M_\sigma v_{j(\sigma)}=0$. Test (1) on
$$
 x(t)=\sum_{j=1}^h t_j v_j,\qquad \ell(x(t))=\sum_{j=1}^h t_j.
$$
For each $j$ form the forbidden list
$$
 D_j(t_{-j})=
 \bigcup_{\sigma:\,j(\sigma)=j}
 \left\{u-\sum_{i\ne j}t_i\ \middle|\quad
 u\in A_\sigma\!\left(\sum_{i\ne j} t_i M_\sigma v_i\right)\right\}.
$$
It depends only on the other coordinates and is at most countable, since the observation family is finite. If $|\mathbb F|>\aleph_{h-1}$ the free tuple result with $X=\mathbb F$ avoids all these lists. For that tuple, any successful observation in (1) would put $t_{j(\sigma)}$ in its forbidden list. This contradiction proves necessity, even if several tuples represent the same vector.

## Countable enlargement below the threshold

We prove a second set-theoretic lemma. Write $[B]^{<\omega}$ for the finite subsets of a set $B$. For each integer $a\ge1$ and each $B$ with $|B|\le\aleph_{a-1}$, there exists a function $F$ taking every finite $T\subseteq B$ to an at most countable subset $F(T)\subseteq B$ with the following property.

Let $S\subseteq B$ be finite, and let $(T_\sigma)_{\sigma\in\Sigma}$ be a nonempty family of finite subsets of $B$. Suppose that
$$
  \forall E\subseteq S,\quad |E|\le a-1\ \Longrightarrow\
  \exists\sigma\in\Sigma,\quad E\subseteq T_\sigma.
  \tag{3}
$$
Then some $\sigma$ satisfies $S\subseteq F(T_\sigma)$. The same $F$ works for all $S$ and all such families, including ones in which $T_\sigma$ contains elements outside $S$.

For $a=1$ put $F(T)=B$. This also works at any stage if $B$ is finite or countably infinite. For the induction step $a\ge2$, well-order $B$ in the order type of its initial cardinal. For each $b\in B$, the strict initial segment $B_{<b}$ has cardinality less than $\aleph_{a-1}$ and therefore at most $\aleph_{a-2}$. Choose an enlargement $F_b$ from the induction hypothesis at $a-1$ on $B_{<b}$. Define
$$
  F(T)=\bigcup_{b\in T}\bigl(\{b\}\cup F_b(T\cap B_{<b})\bigr)
  \qquad (T\in[B]^{<\omega}).
$$
This finite union is at most countable. For $S=\varnothing$ any observation works. Otherwise let $b$ be the largest element of $S$. Restrict the family to indices satisfying $b\in T_\sigma$, a nonempty collection by (3). For any $E\subseteq S\setminus\{b\}$ of size at most $a-2$, apply (3) to $E\cup\{b\}$. The resulting index remains in the restricted family and $E\subseteq T_\sigma\cap B_{<b}$. Thus the induction hypothesis applied to these intersections gives an index in that family with
$$
  S\setminus\{b\}\subseteq F_b(T_\sigma\cap B_{<b}).
$$
Together with $b\in T_\sigma$ this proves $S\subseteq F(T_\sigma)$. Taking the union over all $b\in T$ in the definition of $F$ is what allows an observed tuple to have support above the largest element of $S$.

## Constructing lists from the measured values

**Sufficiency.** Suppose $|\mathbb F|\le\aleph_{h-1}$. Fix coordinates on $V$ and let $K$ be the subfield of $\mathbb F$ generated over its prime field by the coefficients of $\ell$ and all the $M_\sigma$. There are only finitely many such coefficients. The prime field is finite or countably infinite, and every element generated is a rational expression in those coefficients, so $K$ is at most countable. Choose a Hamel basis $B$ of $\mathbb F$ as a vector space over $K$. It has size at most $|\mathbb F|$, and every scalar has a unique finite expansion in $B$. Its support consists of the basis elements with nonzero coefficient. For a tuple, take the union of its coordinate supports.

Choose $F$ by the enlargement lemma on $B$ at $a=h$. The list based on the measured tuple $y$ is
$$
   A_\sigma(y)=\operatorname{span}_K F(\operatorname{supp}y).
$$
Each list is at most countable, since it consists of finite linear combinations of at most countably many basis elements over an at most countable field. These rules use only the tuple itself.

For a fixed $x$, set $S=\operatorname{supp}\ell(x)$ and $T_\sigma=\operatorname{supp}(M_\sigma x)$. For $b\in B$ let $x_b$ be the vector of $K$-coefficients of $b$ in the coordinates of $x$, viewed as a vector in $V$ using the fixed coordinates. Because every matrix entry lies in $K$, the coefficients of $b$ in $\ell(x)$ and $M_\sigma x$ are respectively $\ell(x_b)$ and $M_\sigma x_b$. In particular for $b\in S$ the vector
$$
   w_b=\ell(x_b)^{-1}x_b
$$
has $\ell(w_b)=1$, and $b\in T_\sigma$ exactly when $M_\sigma w_b\ne0$.

Take any $E\subseteq S$ of size at most $h-1$. If each observation missed some element of $E$, the directions $w_b$ for $b\in E$ would satisfy (2) using fewer than $h$ directions. This contradicts minimality. For $E=\varnothing$ containment holds because the observation family is nonempty. Thus (3) holds. Some $\sigma$ satisfies $S\subseteq F(T_\sigma)$, so its list contains $\ell(x)$. This proves (1).

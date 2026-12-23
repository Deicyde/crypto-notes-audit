# Note 185 · Extra auxiliary vertices cannot lower the parity gadget’s cost

**The minimum cost at the all-zero assignment is $\lfloor(h-a)^2/2\rfloor$, even with arbitrarily many auxiliary vertices.** Here $n=2h\ge4$ is the arity and $a\in\{0,1\}$ the required parity. The [earlier bound](https://github.com/Deicyde/crypto-notes-audit/blob/115aacf183b0aea57b223c56298bc3fa7f07356e/graph-cuts/Corners.md) assumed the minimum possible vertex count. The same construction attains the unrestricted minimum with integer weights. For $n=5610$ and $a=1$, even an asymmetric weighted network with extra vertices and edges between them cannot push the cost below 3,931,208.

The key fact is that at a weight where the cost has zero second difference, one can fix a **single** rule for every auxiliary vertex. It either takes a fixed side or follows one specified variable. These choices are simultaneously optimal for every assignment of that weight. The conclusion concerns the existence of such a choice, even if individual assignments have many other optima.

## 1. The model and general result

Use a finite undirected graph with nonnegative real edge weights, variable terminals $[n]$, two anchors pinned on opposite sides, and any finite number of auxiliary vertices. Count a crossing edge once, adding parallel weights. These are the [anchored terminal conditions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/NoIdealGadget.lean#L27-L45) with weights extended to nonnegative reals. A cut is its full side-one set, including the anchor fixed at one. For $S\subseteq[n]$, minimize over all cuts whose variable terminals on side one are exactly $S$. Assume the minimum is $F_{|S|}$, depending only on the size. The network itself need have no symmetry.

Let $f_0,\ldots,f_{2h}$ be concave in the discrete sense, with $f_j=f_{2h-j}$. Require $F_j-F_0=f_j-f_0$ for all $j$. Suppose at least one of $s=h,h-1$ satisfies
$$
2f_s=f_{s-1}+f_{s+1}.
$$
Then the smallest possible $F_0$ is
$$
\boxed{h(f_1-f_0)-(f_h-f_0).}
$$
The proof will also show how to attain it. Flatness matters. For the complete graph on the variables with unit weights and isolated anchors, $F_j=j(n-j)$ has $F_0=0$ while the boxed expression is $h(h-1)>0$.

## 2. What equality in cut submodularity forces

Write $w(A,B)$ for the weight between disjoint sets and $c(A)$ for the cut weight. Direct counting gives the [submodularity inequality](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/NoIdealGadget.lean#L17-L25) with its exact slack,
$$
c(A)+c(B)-c(A\cap B)-c(A\cup B)=2w(A\setminus B,B\setminus A).
$$

Two classes of terminal assignments will be useful.

* For nested assignments $S\subseteq T$, the intersection and union of any two corresponding optimum cuts are optimal for $S,T$ respectively. Their combined cost cannot fall below $F_{|S|}+F_{|T|}$.
* Call two size-$s$ sets adjacent when they differ by a single swap. If $2F_s=F_{s-1}+F_{s+1}$, the same argument shows that the intersection and union of any corresponding optima are optimal on the two extreme assignments. The weight between their set differences is zero.

In particular the optima for a given assignment are closed under intersection and union. Write $B(S)$ and $D(S)$ for the smallest and largest optimal full cuts under inclusion. Both are monotone. For example, intersect $B(S)$ with $B(T)$ when $S\subseteq T$ and use minimality at $S$. The analogous union proves monotonicity for $D$.

## 3. A classification on one layer

Fix an interior size $1\le s<n$ with zero second difference. All sets in this section have size $s$ unless specified otherwise. For a vertex $v$, let $b(S)$ indicate $v\in B(S)$ and $d(S)$ indicate $v\in D(S)$. Then $b\le d$. We prove that at least one of these statements holds.

1. $b$ vanishes everywhere.
2. $d$ equals one everywhere.
3. There is a variable $x$ such that $b(S)=d(S)=\mathbf1_{\{x\in S\}}$ everywhere.

Suppose the first two statements fail. The following closure property follows from Section 2. If $b$ vanishes on adjacent sets $S,T$, then $B(S)\cup B(T)$ is optimal at $S\cup T$ and omits $v$. Hence $B(S\cup T)$ omits it. By monotonicity, **every size-$s$ subset of $S\cup T$ is a zero of $b$.**

Choose $T$ with $d(T)=0$ and let $U$ be any $(s-1)$-subset of $T$. Among all sets $U\cup\{y\}$ at most one has $b=1$. Otherwise two such cuts intersect in an optimum at $U$ containing $v$, contradicting $D(U)\subseteq D(T)$.

If there is one exceptional extension, write $x$ for its added variable. All size-$s$ sets avoiding $x$ have $b=0$. In the absence of an exception, the same argument gives $b=0$ on the entire layer. In detail, induct on $|U\setminus S|$, starting with the extensions just considered. If positive, choose $t\in U\setminus S$ and distinct $y,z\in S\setminus U$, possible because $|S|=|U|+1$. The sets obtained from $S$ by replacing $y$ or $z$ with $t$ are adjacent and have smaller induction parameter. Their union contains $S$, so the closure property applies. If $x$ was excluded it remains excluded throughout since $x\notin U$.

There must be an exception because $b$ is nonzero somewhere. If $b$ vanished at a set $S$ containing $x$, then for any $y\notin S$ it would also vanish on $(S\setminus\{x\})\cup\{y\}$. Closure would force zero at every set obtained by swapping another element of $S$ for $y$ while keeping $x$. All size-$s$ sets containing $x$ communicate by such swaps, contradicting the exception. This includes the singleton layer, where there is just one set containing $x$. Hence $b(S)=\mathbf1_{\{x\in S\}}$.

Reverse the two anchor roles and complement every cut. Smallest optima on the reflected layer of size $n-s$ are now complements of the old greatest optima, and conversely. This layer still has zero second difference. The preceding reasoning applies because $1-d$ is nonzero somewhere and $1-b$ is not identically one, with arguments complemented. Consequently $d$ also equals membership of a single variable on the original layer. Since $b\le d$ and the layer separates every pair of variables, the two variables agree. This proves the classification.

## 4. Simultaneous choices, including ties

Assign a vertex permanently to side zero if $b\equiv0$. Among the remaining vertices assign it permanently to side one if $d\equiv1$. Every other vertex must follow its variable from Section 3. These prescriptions depend on the layer but make no further choices based on the assignment. The issue is to realize all of them **in the same optimum**.

Fix a target $S$. The graph of size-$s$ sets under swaps is connected, since one can replace unwanted elements one at a time. Choose a finite walk visiting all its vertices and ending at $S$. At the first assignment $Y$ start with $C=B(Y)$. When moving from $Y$ to an adjacent $X$, update the current optimum by
$$
C\ \longleftarrow\ (C\cap D(X))\cup B(X).
$$
The intersection is optimal on $Y\cap X$ by the adjacent case of Section 2. Its union with $B(X)$ is optimal at $X$ by the nested case of Section 2. A vertex prescribed zero is never introduced. A vertex prescribed one enters when the walk reaches any assignment where $b=1$, and $d\equiv1$ prevents its removal thereafter. Every vertex prescribed to follow a variable is forced in every optimum by $b=d$ on this layer. At the end all prescriptions hold simultaneously. The same reasoning applies for each target.

## 5. Charging the cost of a whole variable class

Let $C_0,C_1$ be the two fixed classes and let $V_x$ consist of the vertices following variable $x$. In particular $x\in V_x$, and the two anchors lie in their respective fixed classes. No positive-weight edge joins $V_x$ to $V_y$ for $x\ne y$. Compare two assignments swapping $x,y$ at size $s$ using the simultaneous optima. Their set differences are exactly $V_x,V_y$, so Section 2 applies.

Write $u_x=w(V_x,C_0)$, $v_x=w(V_x,C_1)$ and $D_x=u_x+v_x$. From an optimal all-zero assignment, force the **entire** class $V_x$ to side one and leave everything else unchanged. This realizes the singleton assignment. Internal edges of $V_x$ cannot become cut, and the whole boundary has weight $D_x$. Hence
$$
D_x\ge F_1-F_0.
$$

Using the prescribed classes at any assignment $T$ gives a feasible cut of cost
$$
R(T)=w(C_0,C_1)+\sum_x v_x+\sum_{x\in T}(u_x-v_x).
$$
It is optimal at every size-$s$ assignment. Swapping two variables shows all slopes $u_x-v_x$ equal one number $\lambda$. Feasibility at sizes $s-1$ and $s+1$ gives $F_{s+1}-F_s\le\lambda\le F_s-F_{s-1}$. Both ends agree by flatness. Consequently
$$
F_s=w(C_0,C_1)+\tfrac12\sum_x D_x+(s-h)\lambda.
$$

If $s=h$ this already gives the desired central cost. If $s=h-1$, add $\lambda=F_h-F_{h-1}$ to obtain the same identity at the center. Thus in either case
$$
F_h-h(F_1-F_0)=w(C_0,C_1)+\tfrac12\sum_x\bigl(D_x-(F_1-F_0)\bigr)\ge0.
$$
This proves the lower bound in Section 1. At equality the boundary of each $V_x$ has weight exactly $F_1-F_0$ and the two fixed classes have no positive edge between them.

## 6. Attainment and the parity case

Put $\Delta_i=f_i-f_{i-1}$ for $1\le i\le n$ and $c_i=(\Delta_i-\Delta_{i+1})/2$ for $1\le i<n$. Concavity gives $c_i\ge0$ and symmetry gives $\sum_i c_i=(\Delta_1-\Delta_n)/2=\Delta_1$. For each $c_i>0$ use one auxiliary vertex joined to every variable with weight $c_i$ and to anchors zero and one with weights $c_i(2i-n)_+$ and $c_i(n-2i)_+$, respectively. Here $x_+=\max(x,0)$. At weight $j$ its cost is
$$
c_i\min\{j+(n-2i)_+,\ n-j+(2i-n)_+\}.
$$
Its consecutive differences are $+c_i$ through step $i$ and $-c_i$ thereafter. The sum therefore has initial difference $\Delta_1$ and successive drops $2c_i$, exactly reproducing $f$ up to a constant. At $j=h$ each cost is $hc_i$, so the lower bound is attained.

For [the parity profile](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Gadget.lean#L54-L73) take
$$
f_j-f_0=\tfrac12\left(j(n-j)+((j+a)\bmod2)-a\right).
$$
It has $\Delta_1=h-a$, zero second difference at satisfying weights and $c_i=1$ precisely at interior violating weights. One of $h,h-1$ satisfies the equation. If $d=h-a$ then
$$
h\Delta_1-(f_h-f_0)=\tfrac12\left(d^2-(d\bmod2)\right)=\lfloor d^2/2\rfloor.
$$
In particular the [published gadget's](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000185-minimum-bisection-no-ptas/tex/gadget.tex#L19-L31) all-zero cost can be reduced to this value and no further within the stated model. The result fixes the exact profile for every terminal assignment. It imposes no lower bound on constructions that need only approximate the profile or only work for a subset of assignments.

## Scope and independent checks

**The crossing convention is essential.** For comparison, if one charges only arcs running from side one to side zero, a directed star with weights $2c_i(n-i)/n$ from each variable to the auxiliary and $2c_i i/n$ in reverse has cost
$$
\frac{2c_i}{n}\min\{(n-i)j,\ i(n-j)\}.
$$
This vanishes at both endpoints and its consecutive differences drop by $2c_i$ at $i$. Summing therefore reproduces the same symmetric profile up to a constant, now with zero baseline. The undirected graph in the theorem charges every crossing regardless of direction.

The general result is a written proof. Run **python3 -B projection.py** and compare the [recorded output](projection.log). The [script](projection.py) makes three independent finite checks.

* For every interior layer through six variables, it enumerates the possible pairs of Boolean patterns $b\le d$ under the two closure conditions. Zeros of $b$ propagate across all size-$s$ subsets of an adjacent union. Dually, ones of $d$ propagate across all size-$s$ supersets of an adjacent intersection. Among 1,831 such nested pairs, every one of the 70 with $b$ nonempty and $d$ not full is a variable projection.
* With four variables and at most two auxiliaries, it tries every binary variable-to-auxiliary weight, weight 0 through 2 between auxiliaries and signed auxiliary anchor bias from $-4$ through $4$. A bias is the weight to anchor zero minus that to anchor one. Adding equal weights to both anchors only adds a constant, so the check realizes each bias using just one anchor. The variable biases are forced by the singleton increments. Among 62,353 initial choices it finds 447 matching labeled networks. It enumerates all auxiliary cuts and checks every step of the walk. An additional sharp example subdivides one edge on each of the two four-variable stars and adds a leaf. Two of its prescribed optima lie strictly between the smallest and largest, so the check exercises simultaneous tie resolution.
* It verifies attainment and the directed comparison on 1,820 symmetric concave profiles with $c_i$ in $\{0,1,2\}$ and even arity 4 through 14 satisfying the central flatness condition.

These checks do not replay or modify the upstream Lean proof.

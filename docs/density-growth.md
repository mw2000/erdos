# Density growth for sumsets in ℤ × T

> **Status: informal argument, reviewed, with corrections pending recheck.** One referee checked Lemmas 1–7 line by line. The referee found the results and constants correct and raised four repairs: Lemma 3's thresholds and uniform geodesics, Lemma 6's sign case, the cumulative error target in §7, and notation in Lemma 7. This revision makes those repairs, and they have not been rechecked. Nothing is formalized. The argument replaces the ergodic proof of the density-growth lemma (§3 of the independent-route report) with an elementary one that has explicit constants. It also checks the growth that §4 of that report needs. Please report gaps against the numbered steps below.

**Main result.** Let $G=\mathbb Z\times T$ with $T$ finite abelian. Suppose $X\subset G$ contains $0$, generates $G$, and has lower uniform tail density at least $\delta$, counted over full fibers. Then $d(kX)\ge\min\bigl(\tfrac12,\ \delta+(k-1)\tfrac{\delta}{13}\bigr)$ for every $k\ge1$. Moreover, $2\lceil 7/\delta\rceil\,X$ contains every element of large enough height. Neither constant depends on $|T|$ or on $X$.

The proof uses only Fekete's lemma, pigeonhole, Markov's inequality and Cauchy–Schwarz. Only the thresholds that say how far out and how long the windows must be are left inexplicit.

## 1. Setting and density

Let $m=|T|$. The *height* of $g=(n,f)\in G$ is $h(g)=n$. Every count below is over full fibers. For $Y\subset G$, integers $n$, and $R\ge1$, set

$$Y(n,R)=\frac{|Y\cap([n,n+R)\times T)|}{Rm}\in[0,1],\qquad b_Y(n)=\frac{|Y\cap(\{n\}\times T)|}{m}.$$

**Definition.** The *lower uniform tail density* is $d(Y)=\lim_{R\to\infty}\liminf_{n\to\infty}Y(n,R)$.

**Lemma 1.** The limit exists, and:

- **(P)** For each $\eta>0$ there are $R_0$ and $N_0$ with $Y(n,R)\ge d(Y)-\eta$ for all $R\ge R_0$ and $n\ge N_0$.
- **(Q)** For each $R$ and each $\eta>0$, $Y(n,R)\le d(Y)+\eta$ for arbitrarily large $n$.

*Proof.* Let $f(R)=\liminf_n R\,Y(n,R)$. Splitting a window gives $f(R_1+R_2)\ge f(R_1)+f(R_2)$, so by Fekete's lemma $f(R)/R\to\sup_R f(R)/R=d(Y)$. This gives (Q).

For (P), pick $R^*$ with $f(R^*)/R^*>d-\eta/4$. Pick $N_0$ such that every $n\ge N_0$ has $R^*Y(n,R^*)\ge f(R^*)-\eta R^*/4$. Tile $[n,n+R)$ by blocks of length $R^*$ plus a remainder shorter than $R^*$. This gives $Y(n,R)\ge(1-R^*/R)(d-\eta/2)\ge d-\eta$ once $R$ is large. ∎

Two facts are immediate. Translation preserves $d$, and $Y\subset Y'$ implies $d(Y)\le d(Y')$.

**Lemma 2 (doubling covers).** If $d(Y)>\tfrac12$, then $2Y$ contains every $g\in G$ of large enough height.

*Proof.* Apply (P) with $\eta<d(Y)-\tfrac12$. Let $g=(n,f)$ with $n\ge 2N_0+R_0$, and let $I=[N_0,n-N_0]$. Then $|I|\ge R_0$, so $Y_I=Y\cap(I\times T)$ has more than $|I|m/2$ elements. The map $y\mapsto g-y$ is a bijection of $I\times T$, so $g-Y_I$ also has more than half of $I\times T$. The two sets therefore meet: $y_1=g-y_2$ with $y_1,y_2\in Y$. ∎

## 2. Statement

**Theorem.** Let $X\subset G$ with $0\in X$, $X$ generating $G$ as a group, and $d(X)\ge\delta>0$. Then:

1. $d(kX)\ge\min\bigl(\tfrac12,\ \delta+(k-1)\delta/13\bigr)$ for every $k\ge1$.
2. With $K=\lceil 7/\delta\rceil$, $d(KX)>\tfrac12$. Hence $kX$ contains every element of large enough height for some $k\le 2K\le 14/\delta+2$.

When $\delta>\tfrac12$, both parts are immediate from Lemma 2 and monotonicity. From here on assume $\delta\le\tfrac12$. The theorem never needs $X$ to be bounded below.

Notation: $Y_j=jX$. Because $0\in X$, $Y_j\subset Y_{j+1}$, and $Y_j+x\subset Y_{j+1}$ for every $x\in X$. For a window $W=[u,u+S)\times T$, write $a_j(W)=Y_j(u,S)$.

## 3. Why one window must serve every layer

The ergodic proof bounds the increment $\mu((j+1)X)-\mu(jX)\ge\delta/12$ for a single ergodic measure $\mu$. It then minimizes over measures at the last layer. It never claims a global per-step bound $d((j+1)X)-d(jX)\ge c\delta$, and neither does this note.

A finitary version that picks a near-minimal window separately for each step proves only $\Delta\gtrsim\alpha\delta$, where $\alpha$ is the current density. The loss comes from bounding correlations. Without homogeneity, a short stretch of window where the layer is unusually dense inflates the correlation by about $\Delta$ instead of $\alpha\Delta$. A multiplicative increment needs about $\log(1/\delta)/\delta$ steps to reach a constant density. That is too slow for §4, which has only about $r/100$ steps at $\delta\approx1/r$.

The argument below therefore finds one window $W$ in which **every** layer $Y_1,\dots,Y_K$ is homogeneous at a common scale and the last layer is near its minimum (Lemma 7). It then runs the whole chain of increments inside that window. This is the finitary stand-in for working with one ergodic minimizing measure.

## 4. Short words fill a dense set of lags

Give $G$ the word length $|g|$ for the symmetric generating set $(X-X)\setminus\{0\}$. This set generates $G$ because $X\subset X-X$.

**Lemma 3.** Fix $M\ge1$. There is a set $U=U(M)\subset G$ such that:

- every $g\in U$ has $|g|\le 2M-1$, and
- for each $\eta>0$, every large enough $R$ satisfies $|U\cap([0,R)\times T)|\ge(\min(1,M\delta)-\eta)Rm$.

*Proof.* There are two cases.

**Case A: some $g$ has $|g|\ge 2M-2$.** Take a geodesic $0=v_0,v_1,\dots,v_{2M-2}$ and set $g_i=v_{2i}$ for $0\le i<M$. Two distinct $g_i$ are at distance at least $2$. If $(g_i+X)\cap(g_k+X)\ne\emptyset$, then $g_i-g_k\in X-X$ and their distance is at most $1$, a contradiction. So the translates are pairwise disjoint. Let $U=\bigcup_i(g_i+X)$. Each $g_i+x$ has $|g_i+x|\le 2i+1\le 2M-1$.

The count of each translate comes from (P), applied to $X$ at $\eta/(2M)$ with thresholds $R_X,N_X$. Let $C_0\ge\max_i|h(g_i)|$. If $x\in X$ has height in $[\max(N_X,C_0),\,R-C_0)$, then $g_i+x$ has height in $[0,R)$. Assume $R-2C_0-N_X\ge R_X$. Then that height range is a tail window of length at least $R-2C_0-N_X$, so

$$|(g_i+X)\cap([0,R)\times T)|\ \ge\ \Bigl(\delta-\frac{\eta}{2M}\Bigr)(R-2C_0-N_X)\,m\ \ge\ \Bigl(\delta-\frac{\eta}{M}\Bigr)Rm,$$

where the last step needs $\delta(2C_0+N_X)\le\eta R/(2M)$. That holds when $R\ge 2M(2C_0+N_X)/\eta$, using $\delta\le1$. Summing over the $M$ disjoint translates gives at least $(M\delta-\eta)Rm$.

**Case B: every $g$ has $|g|\le 2M-3$.** Let $U=G$. ∎

**Uniform choices.** Lemma 3 is used only for $1\le M\le M_{\max}=\lceil(1+\delta_0/50)/\delta_0\rceil$, with $\delta_0$ fixed in §7. For each such $M$, fix once the case (A or B) and, in Case A, the geodesic and the points $g_i$. Let $C_0$ be the maximum of $|h(g_i)|$ over all these geodesics. Apply (P) to $X$ once, at $\eta/(2M_{\max})$, which is at most $\eta/(2M)$ for every $M$ used, with thresholds $R_X,N_X$. Then the bound above holds for every $M\le M_{\max}$ simultaneously, whenever

$$R\ \ge\ R_X+2C_0+N_X\qquad\text{and}\qquad R\ \ge\ 2M_{\max}(2C_0+N_X)/\eta .$$

For each $g\in U\cap([0,R)\times T)$, fix a shortest representation $g=\sum_{i\le\ell}(x_i-x_i')$ with $x_i,x_i'\in X$. Only finitely many $g$ and finitely many $M$ are used, so we can set

$$C(R)=\max\Bigl(R,\ \max\ |h(x_i)|,\ \max\ |h(x_i')|\Bigr)<\infty,\qquad D(R)=4M_{\max}C(R),$$

where the inner maxima run over all those representations. Every partial sum of a representation has height at most $D(R)$.

## 5. Two bounds inside one window

Fix a layer $Y=Y_j$ and $Y'=Y_{j+1}$, a window $W=[u,u+S)\times T$, and a lag scale $R$. Let $a=a_j(W)$ and $\Delta=a_{j+1}(W)-a_j(W)\ge0$. Define

$$c(g)=\frac{|Y\cap(Y+g)\cap W|}{Sm},\qquad V=\frac1S\sum_{t=u}^{u+S-R}\bigl(Y(t,R)-a\bigr)^2 .$$

**Lemma 4 (lower bound).** Let $C=C(R)$ and $D=D(R)$. Every $g\in U(M)\cap([0,R)\times T)$ satisfies

$$c(g)\ge a-2M\Delta-\xi_2,\qquad \xi_2=\frac{7M(D+C)}{S}.$$

*Proof.* Let $W_v$ be the window of length $S$ starting at height $v$, with $|v-u|\le D+C$. Moving the window from $u$ to $v$ changes every count by at most $|v-u|m$.

Take $x,x'\in X$ with heights at most $C$ in absolute value. Both $Y+x$ and $Y+x'$ lie in $Y'$. So, restricted to $W_v$,

$$|(Y+x)\,\triangle\,(Y+x')|\le 2|Y'|-|Y+x|-|Y+x'|.$$

Also $|(Y+x)\cap W_v|=|Y\cap(W_v-x)|\ge|Y\cap W_v|-Cm$. Together these give

$$|((Y+x)\triangle(Y+x'))\cap W_v|\le 2\Delta Sm+4(D+C)m+2Cm.$$

Now take the representation $g=\sum_{i=1}^{\ell}(x_i-x_i')$ with partial sums $p_i$, so $\ell\le 2M$. Then

$$(Y+p_i)\triangle(Y+p_{i-1})=\bigl((Y+x_i)\triangle(Y+x_i')\bigr)+(p_{i-1}-x_i').$$

Its intersection with $W$ is a translate of the previous bound's set on a window shifted by at most $D+C$. Summing over the $\ell$ steps gives

$$|((Y+g)\triangle Y)\cap W|\le 2\ell\Delta Sm+12M(D+C)m.$$

Finally, $|(Y+g)\cap W|\ge aSm-Dm$, and

$$|Y\cap(Y+g)\cap W|=\tfrac12\bigl(|Y\cap W|+|(Y+g)\cap W|-|((Y+g)\triangle Y)\cap W|\bigr).$$

These combine to the claim. ∎

**Lemma 5 (upper bound).** Averaging over the band of lags,

$$\frac{1}{Rm}\sum_{g\in[0,R)\times T}c(g)\ \le\ a^2+\sqrt{V+R/S}.$$

*Proof.* Each $y\in Y\cap W$ is counted once for every $g$ with $y-g\in Y$. So the left side equals

$$\frac1S\sum_{n=u}^{u+S-1}b_Y(n)\,\beta_n,\qquad \beta_n=Y(n-R+1,R).$$

Write $\beta_n=a+(\beta_n-a)$. The first part contributes $a\cdot\frac1S\sum b_Y(n)=a^2$. For the second, Cauchy–Schwarz with $b_Y\le1$ bounds it by $\bigl(\frac1S\sum_n(\beta_n-a)^2\bigr)^{1/2}$. That sum covers the starting heights $t\in[u-R+1,u+S-R]$, which is $V$'s range plus $R-1$ extra terms, each at most $1$. ∎

**Lemma 6 (the increment, constant δ₀/13).** Suppose $0<\delta_0\le\tfrac12$, $\delta_0\le a\le\tfrac12+\delta_0/100$, and $M=\lceil 2a/\delta_0\rceil$. Suppose also:

- the lags $U$ satisfy $|U\cap([0,R)\times T)|/(Rm)\ge\min(1,2a)-\xi_1$,
- Lemma 4 holds with error $\xi_2$, and
- Lemma 5 holds with error $\xi_3$.

Then, with $\xi=\xi_1+\xi_2+\xi_3$,

$$\Delta\ \ge\ \frac{\delta_0}{13}-\frac{\xi}{12\,\delta_0}.$$

*Proof.* Since $c\ge0$, only the lags in $U$ need to be counted in the lower bound, which gives

$$(\min(1,2a)-\xi_1)\cdot\max(0,\ a-2M\Delta-\xi_2)\ \le\ a^2+\xi_3 .$$

Note that $M\le 2a/\delta_0+1\le 3a/\delta_0$ because $a\ge\delta_0$.

**If $q:=a-2M\Delta-\xi_2<0$,** then $\Delta>(a-\xi_2)/(2M)\ge\delta_0/6-\xi_2/6$, which is stronger than the claim.

**Otherwise $0\le q\le a$.** Let $p=\min(1,2a)$. Then $(p-\xi_1)q\ge pa-2pM\Delta-\xi_1-\xi_2$, so

$$2pM\Delta\ \ge\ pa-a^2-\xi .$$

The main term satisfies $pa-a^2\ge(1-\delta_0/25)a^2$:

- For $a\le\tfrac12$ it equals $a^2$.
- For $\tfrac12<a\le\tfrac12+\delta_0/100$ it equals $a(1-a)$. That is at least $(1-\delta_0/25)a^2$ exactly when $a\le 1/(2-\delta_0/25)$, and $1/(2-x)\ge\tfrac12+x/4$.

Also $0<2pM\le 4aM\le 12a^2/\delta_0$. If $(1-\delta_0/25)a^2-\xi<0$, the bound claimed below is negative and $\Delta\ge0$ (because $Y\subset Y'$) proves it. Otherwise divide, using $a\ge\delta_0$:

$$\Delta\ \ge\ \frac{(1-\delta_0/25)\,\delta_0}{12}-\frac{\xi}{12\delta_0}.$$

Finally, $(1-\tfrac1{50})/12=\tfrac{49}{600}>\tfrac1{13}$. ∎

## 6. A window homogeneous in every layer

**Lemma 7.** Fix $K$, $P$, and $\eta,\tau>0$ with $8\eta\le\tau$. Choose:

- (P)-thresholds $R_0,N_0$ valid at $\eta$ for $Y_K$ (the lemma uses (P) only for $Y_K$; §7 also uses it for $X$);
- scales $R_0\le R_1<R_2<\dots<R_{P+1}$ with $R_{i+1}\ge 4PR_i$;
- a length $\Lambda\ge\max(2R_{P+1},\,16R_{P+1}/\tau)$ (the letter $T$ is reserved for the torsion group);
- by (Q), a starting height $u_0$ far beyond $N_0$, so that $V_0=[u_0,u_0+\Lambda)$ has $a_K(V_0)\le d(Y_K)+\eta$.

Then some $i\le P$ and some window $W$ of length $S=R_{i+1}$ inside $V_0$ satisfy both:

- $a_K(W)\le d(Y_K)+\tau$, and
- at lag scale $R=R_i$, every layer $Y_j$ with $j\le K$ has $V_j\le 20K/P$.

*Proof.* For a layer $Y$ and scale $R$, define the energy

$$E_R=\frac1\Lambda\sum_{t=u_0}^{u_0+\Lambda-R}Y(t,R)^2\in[0,1].$$

Let $W_u$ be the windows of length $S$ starting at $u\in[u_0,u_0+\Lambda-S]$. There are $N_u=\Lambda-S+1\ge \Lambda/2$ of them.

First, expand the square in $V(W_u)$. Use $\frac1S\sum_t Y(t,R)\ge Y(u,S)-2R/S$, and that each $t$ lies in at most $S-R+1$ of the windows. This gives

$$\operatorname{avg}_u V(W_u)\le\frac{\Lambda}{N_u}\bigl(E_R-E_S\bigr)+\frac{4R}{S}.$$

Since the left side is nonnegative, $D_i:=E_{R_i}-E_{R_{i+1}}\ge-4R_i/R_{i+1}$. Set $\tilde D_i=D_i+4R_i/R_{i+1}\ge0$. Then $\operatorname{avg}_uV\le2\tilde D_i+4R_i/R_{i+1}$.

The energies telescope, so $\sum_i\tilde D_i\le1+\sum_i4R_i/R_{i+1}\le2$ for each layer. Over all $K$ layers, some $i$ has $\sum_j\tilde D_i^{(j)}\le2K/P$. At that $i$,

$$\operatorname{avg}_u\sum_jV_j\le\frac{4K}P+\frac{4KR_i}{R_{i+1}}\le\frac{5K}{P}.$$

By Markov's inequality, fewer than a quarter of the $u$ have $\sum_jV_j>20K/P$.

Next, every $W_u$ has $a_K(W_u)\ge d(Y_K)-\eta$, and

$$\operatorname{avg}_u a_K(W_u)\le\frac{\Lambda}{N_u}Y_K(u_0,\Lambda)\le d(Y_K)+\eta+\frac{2S}{\Lambda}.$$

By Markov's inequality again, at most a $(2\eta+2S/\Lambda)/(\tau+\eta)\le\tfrac38$ fraction (using $8\eta\le\tau$ and $S/\Lambda\le\tau/16$) of the $u$ have $a_K(W_u)>d(Y_K)+\tau$. Since $\tfrac14+\tfrac38<1$, some $u$ avoids both bad events. ∎

## 7. Proof of the theorem

**Setup.** Fix $\delta_0\in(0,\delta)$, a number of layers $K\ge1$, a slack $\tau>0$, and an error budget $\beta>0$. Parts 1 and 2 below fix these values. Then choose the remaining parameters in this order:

1. $M_{\max}=\lceil(1+\delta_0/50)/\delta_0\rceil$, and the geodesics and $C_0$ of Lemma 3. These depend only on $X$ and $\delta_0$.
2. $\eta\le\min(\tau/8,\ \delta-\delta_0,\ \beta)$.
3. $P\ge 21K/\beta^2$.
4. Thresholds from (P): $R_X,N_X$ for $X$ at $\eta/(2M_{\max})$, which also serve at $\eta$, and $R_0,N_0$ for $Y_K$ at $\eta$.
5. Scales: $R_1\ge\max\bigl(R_0,\ R_X+2C_0+N_X,\ 2M_{\max}(2C_0+N_X)/\eta\bigr)$. Then, one at a time, $R_{i+1}\ge\max\bigl(4PR_i,\ 7M_{\max}(D(R_i)+C(R_i))/\beta\bigr)$. Each $R_{i+1}$ depends on $C(R_i)$, so the scales must be chosen in this order.
6. $\Lambda$ and $u_0$ as in Lemma 7, with $u_0\ge\max(N_0,N_X)+R_{P+1}+D(R_P)+C(R_P)$. Then every window used below, including the shifted windows in Lemma 4, lies in the tail.

Take $W$ (of length $S=R_{i+1}$, with lag scale $R=R_i$) from Lemma 7. The three errors of Lemma 6 then satisfy:

- $\xi_1=\eta\le\beta$, by Lemma 3, since $M\delta\ge M\delta_0\ge 2a$ gives $\min(1,M\delta)-\eta\ge\min(1,2a)-\eta$;
- $\xi_2=7M(D+C)/S\le\beta$, by the choice of $R_{i+1}$;
- $\xi_3=\sqrt{V_j+R/S}\le\sqrt{20K/P+1/(4P)}\le\sqrt{21K/P}\le\beta$.

So $\xi\le3\beta$ at every step. Because $W$ is long and in the tail and $\eta\le\delta-\delta_0$, $a_1(W)\ge\delta-\eta\ge\delta_0$. Since $Y_j\supset X$, every layer then has $a_j(W)\ge\delta_0$.

As long as $a_j(W)\le\tfrac12+\delta_0/100$, Lemma 6 applies to the step from layer $j$ to layer $j+1$ inside the same $W$. **The errors add up over the steps:** if the steps $1,\dots,k-1$ all apply, then

$$a_k(W)\ \ge\ \delta_0+(k-1)\frac{\delta_0}{13}-(k-1)\frac{3\beta}{12\delta_0}.$$

**Part 1.** Suppose $d(kX)<\min(\tfrac12,\delta+(k-1)\delta/13)$. Choose $\delta_0<\delta$ so that the gap

$$\gamma=\min\bigl(\tfrac12,\ \delta_0+(k-1)\delta_0/13\bigr)-d(kX)$$

is still positive. Set $K=k$, $\tau=\gamma/2$, and $\beta=\delta_0\gamma/k$, so that $P\ge 21k^3/(\delta_0\gamma)^2$. Every layer has $a_j(W)\le a_k(W)\le d(kX)+\tau<\tfrac12$, so all $k-1$ steps apply. The accumulated error is at most $(k-1)\cdot3\beta/(12\delta_0)<\gamma/4$, so

$$a_k(W)\ >\ d(kX)+\gamma-\gamma/4\ >\ d(kX)+\tau.$$

This contradicts Lemma 7's choice of $W$.

**Part 2.** Let $K=\lceil7/\delta\rceil$ and suppose $d(KX)\le\tfrac12$. Take $\delta_0\in[0.99\delta,\delta)$, $\tau=\delta_0/200$, and $\beta=\delta_0/(10K)$, so that $P\ge2100K^3/\delta_0^2$. Every layer has $a_j(W)\le\tfrac12+\tau<\tfrac12+\delta_0/100$, so the chain runs through all $K-1$ steps.

For the main term, $K-1\ge7/\delta-1$ gives

$$\delta_0+(K-1)\frac{\delta_0}{13}\ \ge\ \frac{12\delta_0}{13}+\frac{7\delta_0}{13\delta}\ \ge\ 0.99\cdot\frac7{13}\ >\ 0.533.$$

The accumulated error is at most $(K-1)\cdot3\beta/(12\delta_0)\le1/40$. So $a_K(W)>0.533-0.025=0.508$. But Lemma 7 gives $a_K(W)\le\tfrac12+\tau\le0.5025$, a contradiction. So $d(KX)>\tfrac12$, and Lemma 2 finishes the proof with $2K\le14/\delta+2$. ∎

A brute-force check on 400 random periodic examples in $\mathbb Z/q\times\mathbb Z/m$, computing $d(kX)$ exactly from residues, found no violation of Part 1. This is a sanity check, not evidence for the proof.

## 8. The growth §4 needs

**Claim.** For $r\ge100$ and $c=1/1300$, the following holds. Let $A\subset\mathbb N_0$ have weak order at most $r$ and finite exact order, and let $B=A-\min A$. Then there is one $L=L(A,r)$ such that

$$|tB\cap I|\ \ge\ c\,|I|$$

for every integer $t\ge\lceil r^2/100\rceil$ and every interval $I$ of integers with $|I|\ge L$ and $\min I\ge L$.

*Proof.*

1. **$d(rB)\ge1/r$.** Let $a=\min A$. Because $0\in B$, $jA=ja+jB\subset ja+rB$ for $j\le r$. Weak order $r$ then gives $[N,\infty)\subset\bigcup_{j\le r}(ja+rB)$. For a window $I$ beyond $N$, $|I|\le\sum_{j\le r}|rB\cap(I-ja)|\le r|rB\cap I|+r^2a$.
2. **$rB$ generates $\mathbb Z$.** If $g=\gcd(B)$, then $kA\subset ka+g\mathbb Z$. Finite exact order puts both $n$ and $n+1$ in $kA$ for large $n$, so $g=1$. And $rB\supset B$.
3. **Rounding.** Let $t_0=\lceil r^2/100\rceil$ and $k=\lfloor t_0/r\rfloor$. For $r\ge100$, $k\ge\lfloor r/100\rfloor\ge\max(1,\ r/100-1)$, and $kr\le t_0$, so $k(rB)\subset t_0B\subset tB$ for every $t\ge t_0$.
4. **Constant.** Part 1 with $\delta=1/r$ gives
$$d(t_0B)\ \ge\ \min\Bigl(\tfrac12,\ \frac{k+12}{13r}\Bigr)\ \ge\ \frac{r/100+11}{13r}\ =\ \frac1{1300}+\frac{11}{13r}.$$
5. **Epsilon loss.** The margin $11/(13r)>0$ absorbs the loss in (P). Apply (P) once to $t_0B$ with $\eta=11/(13r)$, and set $L=\max(R_0,N_0)$. Monotonicity in $t$ makes this one $L$ serve every $t\ge t_0$. ∎

$c$ does not depend on $r$ or $A$; $L$ may. **For $r<100$, $k$ can be $0$ and the claim can fail**, because $B$ itself can have density $0$. §4 restricts to large $r$ anyway.

## 9. The use in §1 (Q ≅ ℤ × T)

The theorem applies to the rank-one quotient $Q$ of §1 when the following conditions hold:

- **$Q$ is finitely generated of rank one,** so $Q\cong\mathbb Z\times T$ with $T$ finite.
- **The height is a group homomorphism $\varphi:Q\to\mathbb R$ that is not identically zero.** It then vanishes on $T$, because $\mathbb R$ has no torsion, and equals $c\cdot(\mathbb Z\text{-coordinate})$ with $c\ne0$. Choose the sign so that "high" means $\varphi$ large. Windows in $\varphi$ then correspond to windows in the $\mathbb Z$-coordinate after rescaling by $|c|$.
- **δ is normalized so that all of $Q$ has density 1,** counting full fibers per unit of the $\mathbb Z$-coordinate. Under that normalization, $k\le14/\delta+2$ does not depend on $|T|$. A normalization by count per unit of $\varphi$-length changes δ by the factor $|c|/|T|$.

The argument uses no measures. If the ergodic version is kept instead, the measure needs to be invariant only under the $\mathbb Z$-shift. Every quantity in that version is a full-fiber count, and those counts are unchanged by translation in $T$.

## 10. Relation to the ergodic proof

The ergodic proof in §3 of the original report is also correct. For an ergodic measure it gives $\Delta\ge\alpha/(4M)\ge\delta/12$ with $M=\lfloor2\alpha/\delta\rfloor+1$. The minimum of the last layer's density over invariant measures is attained at an ergodic measure, so no extra margin step is needed.

This note replaces three ingredients of that proof:

- the mean ergodic theorem, by the energy-increment window of Lemma 7;
- the correlation identity, by the Cauchy–Schwarz bound of Lemma 5;
- the choice of an ergodic minimizer, by the Markov selection in Lemma 7.

## 11. Open points for the referee

- The four repairs from the first review should be rechecked: the thresholds at $\eta/(2M_{\max})$ and the uniform geodesics in Lemma 3, the negative case in Lemma 6, the error budget $\beta$ and the bound $P\ge21K/\beta^2$ in §7, and the renamed length $\Lambda$ in Lemma 7.
- The order of parameter choices in §7 matters. $C(R)$ is a property of the fixed set $X$ and can be huge, so each $R_{i+1}$ must be chosen after $R_i$.
- §9 depends on how §1 defines the height on $Q$. That definition has not been rechecked here.

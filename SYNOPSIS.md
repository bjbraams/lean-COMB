# Core knowledge in combinatorial enumeration and formal series

This synopsis collects definitions and principal theorems of combinatorial
enumeration and of the algebra of polynomials, finite sums and formal series
that supports it. It covers formal power and Laurent series, Lagrange
inversion, ordinary and exponential generating functions, binomial
coefficients and finite differences, hypergeometric summation, Stirling, Bell
and Lah numbers, integer partitions, the finite operator (umbral) calculus with
Appell and Sheffer sequences, Riordan arrays, Bernoulli and Euler numbers and
polynomials, Catalan numbers and tree series, and coefficient asymptotics. The
[bibliography](COMB-bib.md) and reference guide give the mathematical sources.
Proofs are outside its scope. The synopsis has 16 numbered sections. Statement
$x.y$ is the $y$-th statement of section $x$, and the reference guide follows
the same sections.

Throughout, $K$ is a commutative ring with identity. Where a statement divides
by positive integers, $K$ is a $\mathbb Q$-algebra; where it uses fractions,
$K$ is a field of characteristic $0$. Write $\mathbb N=\{0,1,2,\ldots\}$ and
$[n]=\{1,\ldots,n\}$, with $[0]=\varnothing$. For a series or polynomial $f$,
$[x^n]f$ is the coefficient of $x^n$. The Iverson bracket $[P]$ is $1$ if $P$
holds and $0$ otherwise, and $\delta_{nk}=[n=k]$.

For $n\in\mathbb N$ the **falling** and **rising factorials** are
$$x^{\underline n}=x(x-1)\cdots(x-n+1),\qquad
x^{\overline n}=x(x+1)\cdots(x+n-1),$$
both equal to $1$ for $n=0$. They are related by
$x^{\overline n}=(-1)^n(-x)^{\underline n}=(x+n-1)^{\underline n}$. The
Pochhammer symbol of the hypergeometric literature is $(a)_n=a^{\overline n}$;
some combinatorial texts use $(x)_n$ for the falling factorial instead. The
**binomial coefficient** $\binom xk=x^{\underline k}/k!$ is a polynomial in $x$
for $k\in\mathbb N$, and $\binom xk=0$ for negative integers $k$.

The **Stirling numbers of the first kind** $\left[{n\atop k}\right]$ count
permutations of $[n]$ with $k$ cycles; the signed numbers are
$s(n,k)=(-1)^{n-k}\left[{n\atop k}\right]$. The **Stirling numbers of the second
kind** $\left\{{n\atop k}\right\}$ count partitions of $[n]$ into $k$ nonempty
blocks. The **Lah numbers** $L(n,k)$ count partitions of $[n]$ into $k$
nonempty blocks, each linearly ordered. In each case the value at
$n=k=0$ is $1$, and the value is $0$ when $k>n$ or when exactly one of $n,k$
is $0$. The **Bell numbers** are written $\varpi_n$, to keep $B_n$ for the
Bernoulli numbers. The Bernoulli numbers follow the convention $B_1=-\tfrac12$;
the alternative convention $B_1^+=+\tfrac12$ is $B_n^+=B_n(1)$ and differs from
$B_n$ only at $n=1$.

## 1. Formal power series

The ring $K[[x]]$ consists of all sequences $(a_n)_{n\ge0}$ in $K$, written
$\sum_n a_nx^n$, with termwise addition and the Cauchy product. Its basic
operations are inversion, differentiation, composition, reversion, and, over a
$\mathbb Q$-algebra, the exponential and logarithm.

* **1.1. The ring and its topology.** $K[[x]]$ is a commutative ring
  containing $K[x]$, and it is an integral domain when $K$ is. The **order**
  $\mathop{\mathrm{ord}}f$ of $f\ne0$ is the least $n$ with $[x^n]f\ne0$. If $K$ is
  an integral domain then $\mathop{\mathrm{ord}}(fg)=\mathop{\mathrm{ord}}f+\mathop{\mathrm{ord}}g$.
  A family $(f_i)$ is **summable** when for each $n$ only finitely many $f_i$
  have $[x^n]f_i\ne0$; its sum is then defined coefficientwise. If for each
  $n$ only finitely many $g_i$ have order at most $n$, the product
  $\prod_i(1+g_i)$ is defined in the same way. With these sums $K[[x]]$ is the completion of $K[x]$ in the
  $x$-adic topology.

* **1.2. Units.** A series $f$ is invertible in $K[[x]]$ if and only if its
  constant term $f(0)$ is a unit of $K$. In particular
  $(1-x)^{-1}=\sum_{n\ge0}x^n$. If $K$ is a field, $K[[x]]$ is a local
  principal ideal domain whose nonzero ideals are $(x^n)$, $n\ge0$.

* **1.3. Formal derivative.** The derivative
  $D\sum a_nx^n=\sum na_nx^{n-1}$ is $K$-linear and satisfies the Leibniz
  rule $D(fg)=f\,Dg+g\,Df$, and $D(f^{-1})=-f^{-2}Df$ for invertible $f$. Over a
  $\mathbb Q$-algebra, $Df=0$ if and only if $f$ is constant, and every series
  has a unique antiderivative with constant term $0$.

* **1.4. Composition.** If $g(0)=0$, then the family $(a_ng^n)$ is summable for
  every $f=\sum a_nx^n$, and $f\circ g=\sum_na_ng^n$ is defined. The map
  $f\mapsto f\circ g$ is a ring homomorphism, composition is associative, and
  the chain rule $D(f\circ g)=((Df)\circ g)\,Dg$ holds.

* **1.5. Reversion.** A series $g$ with $g(0)=0$ has a compositional inverse,
  a series $\bar g$ with $\bar g(0)=0$ and $g\circ\bar g=\bar g\circ g=x$, if
  and only if $[x^1]g$ is a unit of $K$. The inverse is unique, and the series
  $g$ with $g(0)=0$ and $[x^1]g$ a unit form a group under composition.

* **1.6. Exponential and logarithm.** Let $K$ be a $\mathbb Q$-algebra, and
  set $\exp x=\sum_{n\ge0}x^n/n!$ and
  $\log(1+x)=\sum_{n\ge1}(-1)^{n-1}x^n/n$. For $f,g$ with zero constant term,
  $\exp(f+g)=\exp f\,\exp g$, $\log(\exp f)=f$ and $\exp(\log(1+f))=1+f$, and
  $D\log(1+f)=Df/(1+f)$. Hence $\exp$ is a group isomorphism from the additive
  group $xK[[x]]$ onto the multiplicative group $1+xK[[x]]$, with inverse
  $\log$.

* **1.7. Powers and roots.** Over a $\mathbb Q$-algebra, for $a\in K$ set
  $(1+x)^a=\exp(a\log(1+x))$. Then
  $$(1+x)^a=\sum_{n\ge0}\binom anx^n\qquad\text{(binomial series)},$$
  $(1+x)^a(1+x)^b=(1+x)^{a+b}$, and $((1+x)^a)^b=(1+x)^{ab}$. For every
  $f\in1+xK[[x]]$ and every integer $m\ge1$ there is a unique
  $g\in1+xK[[x]]$ with $g^m=f$.

* **1.8. Formal differential equations.** Over a $\mathbb Q$-algebra, for
  $a\in K[[x]]$ and $c\in K$, the equation $Dy=ay$ has the unique solution
  $y=c\exp(\int a)$ with $y(0)=c$, where $\int a$ is the antiderivative with
  constant term $0$. More generally, for $F\in K[[x,y]]$ the equation
  $Dy=F(x,y)$ has a unique solution $y\in xK[[x]]$.

* **1.9. Several variables.** $K[[x_1,\ldots,x_m]]$ is defined in the same
  way. A series is a unit if and only if its constant term is a unit, and
  series $g_1,\ldots,g_m$ with zero constant terms may be substituted for the
  variables. The substitution has a compositional inverse if and only if the
  Jacobian matrix of $(g_1,\ldots,g_m)$ at $0$ is invertible over $K$.

* **1.10. Implicit function theorem.** Let $a\in K[[x,y]]$ with $a(0,0)=0$
  and $\partial_ya(0,0)$ a unit of $K$. Then there is a unique $f\in xK[[x]]$
  with $a(x,f)=0$.

## 2. Formal Laurent series, residues, and algebraic and D-finite series

Laurent series allow finitely many negative powers. The residue gives the
formal version of contour integration, and algebraic and D-finite series are
the two main classes of series defined by equations.

* **2.1. The Laurent series ring.** $K((x))$ consists of the series
  $\sum_{n\ge n_0}a_nx^n$ with $n_0\in\mathbb Z$. It equals the localization
  $K[[x]][x^{-1}]$, and when $K$ is a field it is a field, the field of
  fractions of $K[[x]]$. The order extends to a discrete valuation on
  $K((x))$.

* **2.2. Residue.** The **residue** is $\mathop{\mathrm{res}}f=[x^{-1}]f$. For all
  $f,g\in K((x))$, $\mathop{\mathrm{res}}(Df)=0$ and
  $\mathop{\mathrm{res}}(f\,Dg)=-\mathop{\mathrm{res}}(g\,Df)$. Over a
  $\mathbb Q$-algebra a Laurent series is a derivative if and only if its
  residue is $0$.

* **2.3. Logarithmic derivative.** If $K$ is a field and
  $f\in K((x))$ is nonzero, then $\mathop{\mathrm{res}}(Df/f)=\mathop{\mathrm{ord}}f$,
  the integer read as an element of $K$.

* **2.4. Change of variables in the residue.** Let $K$ be a field, and let
  $g\in xK[[x]]$ be nonzero, of order $k$. Then
  $f\circ g$ is defined for every $f\in K((x))$, and
  $$\mathop{\mathrm{res}}\bigl((f\circ g)\,Dg\bigr)=k\mathop{\mathrm{res}}f.$$

* **2.5. Algebraic series.** Let $K$ be a field. A series
  $f\in K[[x]]$ is **algebraic** if $P(x,f)=0$ for some nonzero polynomial
  $P\in K[x,y]$, and **rational** if it is a quotient of polynomials. The
  algebraic series form a subring of $K[[x]]$ containing the rational series.
  The Hadamard (coefficientwise) product of two rational series is rational,
  and over a field of characteristic $0$ the Hadamard product of a rational and
  an algebraic series is algebraic. The diagonal
  $\sum_n a_{nn}x^n$ of a rational series $\sum a_{mn}x^my^n$ in two variables
  is algebraic.

* **2.6. D-finite series and P-recursive sequences.** Let $K$ be a field of
  characteristic $0$. A series $f$ is **D-finite** if it satisfies a linear
  differential equation $\sum_{i=0}^dp_i(x)D^if=0$ with polynomial
  coefficients, not all zero. A sequence $(a_n)$ is **P-recursive** if it
  satisfies a recurrence $\sum_{j=0}^eq_j(n)a_{n+j}=0$ for all $n\ge0$ with
  polynomial coefficients, $q_e\ne0$. A series is D-finite if and only if its
  coefficient sequence is P-recursive. D-finite series are closed under sums,
  products and Hadamard products, and under substitution of an algebraic
  series with zero constant term; every algebraic series is D-finite.

* **2.7. Puiseux's theorem.** If $K$ is algebraically closed of
  characteristic $0$, the algebraic closure of $K((x))$ is the field
  $\bigcup_{m\ge1}K((x^{1/m}))$ of fractional Laurent series.

## 3. Lagrange inversion

Lagrange inversion expresses the coefficients of a compositional inverse, and
of functions of it, through coefficients of powers of a known series.

* **3.1. Lagrange inversion formula.** Let $K$ be a $\mathbb Q$-algebra and
  $\varphi\in K[[x]]$. There is a unique series $f\in xK[[x]]$ with
  $f=x\,\varphi(f)$. For every $H\in K[[x]]$ and $n\ge1$,
  $$[x^n]H(f)=\frac1n[x^{n-1}]H'(x)\varphi(x)^n,$$
  and in particular $[x^n]f^k=\frac kn[x^{n-k}]\varphi(x)^n$ for $1\le k\le n$.
  If $\varphi(0)$ is a unit, the last formula holds for every integer $k$ and
  $H$ may be a Laurent series.

* **3.2. Second form.** In the setting of 3.1, for all $n\ge0$,
  $$[x^n]\frac{H(f)}{1-x\varphi'(f)}=[x^n]H(x)\varphi(x)^n.$$

* **3.3. Residue form (Lagrange–Bürmann).** Let $K$ be a field of
  characteristic $0$, let $g\in xK[[x]]$ have $[x^1]g\ne0$, and let $\bar g$ be
  its compositional inverse. For every $H\in K((x))$ and every nonzero integer
  $n$,
  $$n\,[x^n]H(\bar g)=[x^{-1}]H'(x)\,g(x)^{-n}.$$

* **3.4. Multivariate Lagrange inversion (Good).** Let
  $\varphi_1,\ldots,\varphi_m\in K[[x_1,\ldots,x_m]]$ have unit constant terms,
  and let $f=(f_1,\ldots,f_m)$ be the unique series with zero constant terms
  and $f_i=x_i\varphi_i(f)$. For $H\in K[[x_1,\ldots,x_m]]$ and every
  multi-index $\mathbf n$,
  $$[x^{\mathbf n}]H(f)=[x^{\mathbf n}]\,H(x)\,\varphi(x)^{\mathbf n}
  \det\Bigl(\delta_{ij}-\frac{x_j}{\varphi_i(x)}
  \frac{\partial\varphi_i(x)}{\partial x_j}\Bigr),$$
  where $\varphi^{\mathbf n}=\prod_i\varphi_i^{n_i}$.

* **3.5. Cycle lemma (Raney).** If $a_1,\ldots,a_m$ are integers with sum $1$,
  then exactly one of the $m$ cyclic shifts
  $(a_j,\ldots,a_m,a_1,\ldots,a_{j-1})$ has all of its partial sums positive.
  More generally, if each $a_i\le1$ and the sum is $k\ge1$, exactly $k$ of the
  cyclic shifts have all partial sums positive. With weights on the entries
  this gives a combinatorial proof of $[x^n]f^k=\frac kn[x^{n-k}]\varphi^n$ in
  3.1.

## 4. Generating functions and the symbolic method

The **ordinary** and **exponential generating functions** of a sequence
$(a_n)$ are $\sum a_nx^n$ and $\sum a_nx^n/n!$. The symbolic method translates
constructions on combinatorial classes into operations on these series.

* **4.1. Operations.** For ordinary generating functions, the product
  corresponds to the convolution $c_n=\sum_{k=0}^na_kb_{n-k}$, multiplication
  by $(1-x)^{-1}$ to partial sums, and $xD$ to $a_n\mapsto na_n$. For
  exponential generating functions, the product corresponds to the binomial
  convolution $c_n=\sum_{k=0}^n\binom nka_kb_{n-k}$, and $D$ to the shift
  $a_n\mapsto a_{n+1}$.

* **4.2. Rational generating functions.** Let $K$ be a field, $d\ge1$,
  $\alpha_1,\ldots,\alpha_d\in K$ with $\alpha_d\ne0$, and
  $Q(x)=1+\alpha_1x+\cdots+\alpha_dx^d$. For a sequence $f\colon\mathbb N\to K$
  the following are equivalent:
  - $\sum_nf(n)x^n=P(x)/Q(x)$ for a polynomial $P$ of degree less than $d$;
  - $f(n+d)+\alpha_1f(n+d-1)+\cdots+\alpha_df(n)=0$ for all $n\ge0$.

  When $K$ is algebraically closed of characteristic $0$ and
  $Q(x)=\prod_{i=1}^r(1-\gamma_ix)^{d_i}$ with distinct nonzero $\gamma_i$,
  these conditions are also equivalent to $f(n)=\sum_iP_i(n)\gamma_i^n$ with
  polynomials $P_i$ of degree less than $d_i$. In particular, if $f$ is a polynomial of degree $d$ then
  $\sum_nf(n)x^n=P(x)/(1-x)^{d+1}$ with $\deg P\le d$ and $P(1)\ne0$.

* **4.3. Inclusion–exclusion and binomial inversion.** For functions $f,g$
  on the subsets of a finite set, $g(T)=\sum_{U\supseteq T}f(U)$ for all $T$ if
  and only if $f(T)=\sum_{U\supseteq T}(-1)^{|U\setminus T|}g(U)$ for all $T$.
  For sequences, $b_n=\sum_k\binom nka_k$ for all $n$ if and only if
  $a_n=\sum_k(-1)^{n-k}\binom nkb_k$ for all $n$; for exponential generating
  functions this is $B(x)=e^xA(x)$. The number of derangements of $[n]$ is
  $D_n=n!\sum_{k=0}^n(-1)^k/k!$, with exponential generating function
  $e^{-x}/(1-x)$.

* **4.4. Möbius inversion.** On a locally finite poset $P$ the zeta function
  $\zeta(s,t)=[s\le t]$ is invertible in the incidence algebra, with inverse the
  Möbius function $\mu$. For $f,g\colon P\to K$ with every principal order ideal
  finite, $g(t)=\sum_{s\le t}f(s)$ for all $t$ if and only if
  $f(t)=\sum_{s\le t}g(s)\mu(s,t)$ for all $t$. On the Boolean lattice of
  subsets $\mu(S,T)=(-1)^{|T\setminus S|}$; on the divisor lattice $\mu$ is the
  number-theoretic Möbius function; on the lattice of set partitions of $[n]$,
  $\mu(\hat0,\hat1)=(-1)^{n-1}(n-1)!$.

* **4.5. Exponential formula.** Let $K$ be a $\mathbb Q$-algebra and
  $g\colon\{1,2,\ldots\}\to K$. Define
  $f(n)=\sum_\pi\prod_{B\in\pi}g(|B|)$, the sum over all set partitions $\pi$
  of $[n]$, with $f(0)=1$. Then
  $$\sum_{n\ge0}f(n)\frac{x^n}{n!}=\exp\Bigl(\sum_{n\ge1}g(n)\frac{x^n}{n!}\Bigr).$$
  Weighting each block by $y$ gives
  $\sum_{n,k}h(n,k)y^kx^n/n!=\exp\bigl(y\sum g(n)x^n/n!\bigr)$, where
  $h(n,k)$ is the sum over partitions with $k$ blocks. More generally, if
  $h(n)=\sum_\pi f(|\pi|)\prod_{B\in\pi}g(|B|)$ with $f(0)=1$, then
  $E_h=E_f\circ E_g$ for the exponential generating functions, where
  $E_g$ has zero constant term (compositional formula).

* **4.6. Labelled constructions.** For labelled classes with exponential
  generating functions $A$ and $B$ and $A(0)=0$: disjoint union, labelled
  product, sequence, set and cycle construction have generating functions
  $A+B$, $AB$, $(1-A)^{-1}$, $\exp A$ and $\log(1-A)^{-1}$.

* **4.7. Unlabelled constructions.** For unlabelled classes with ordinary
  generating functions $A$ and $A(0)=0$: sequence, multiset and set
  (without repetition) constructions have generating functions $(1-A)^{-1}$,
  $$\prod_{n\ge1}(1-x^n)^{-a_n}=\exp\Bigl(\sum_{k\ge1}\frac{A(x^k)}k\Bigr),
  \qquad
  \prod_{n\ge1}(1+x^n)^{a_n}=\exp\Bigl(\sum_{k\ge1}(-1)^{k-1}\frac{A(x^k)}k\Bigr),$$
  where $a_n=[x^n]A$, and the cycle construction has
  $\sum_{k\ge1}\frac{\phi(k)}k\log(1-A(x^k))^{-1}$ with Euler's totient $\phi$.

## 5. Binomial coefficients and finite differences

Binomial coefficients are polynomials in their upper argument. The difference
operator plays the role of the derivative for the falling factorials, and
summation that of integration.

* **5.1. Basic identities.** For $n\in\mathbb N$,
  $(x+y)^n=\sum_k\binom nkx^ky^{n-k}$. As polynomials in $x$, for
  $k\in\mathbb Z$,
  $$\binom xk=\binom{x-1}k+\binom{x-1}{k-1},\qquad
  \binom{-x}k=(-1)^k\binom{x+k-1}k,$$
  and $\binom nk=\binom n{n-k}$ for integers $n\ge0$.

* **5.2. Vandermonde convolution.** As polynomials in $x$ and $y$,
  $$\binom{x+y}n=\sum_{k=0}^n\binom xk\binom y{n-k}.$$
  Equivalently, the falling and the rising factorials are of binomial type:
  $(x+y)^{\underline n}=\sum_k\binom nkx^{\underline k}y^{\underline{n-k}}$ and
  $(x+y)^{\overline n}=\sum_k\binom nkx^{\overline k}y^{\overline{n-k}}$.

* **5.3. Standard sums.** For integers $n,m\ge0$:
  $\sum_{k=0}^n\binom km=\binom{n+1}{m+1}$;
  $\sum_{k=0}^n\binom{x+k}k=\binom{x+n+1}n$;
  $\sum_k\binom nk^2=\binom{2n}n$;
  $\sum_{k=0}^m(-1)^k\binom xk=(-1)^m\binom{x-1}m$;
  $\sum_k(-1)^k\binom nk=[n=0]$.

* **5.4. Difference operator.** Let $\Delta f(x)=f(x+1)-f(x)$. Then
  $\Delta x^{\underline n}=nx^{\underline{n-1}}$, $\Delta\binom xn=\binom x{n-1}$,
  and $\Delta^nf(x)=\sum_k(-1)^{n-k}\binom nkf(x+k)$. A polynomial $p$ of degree
  at most $d$ satisfies Newton's formula
  $$p(x)=\sum_{k=0}^d\Delta^kp(0)\binom xk,$$
  and $\Delta^{d+1}p=0$; moreover $\Delta^dx^d=d!$.

* **5.5. Summation.** For integers $a\le b$,
  $\sum_{a\le k<b}\Delta f(k)=f(b)-f(a)$. Hence
  $\sum_{0\le k<n}k^{\underline m}=n^{\underline{m+1}}/(m+1)$. Summation by
  parts reads
  $\sum_{a\le k<b}u(k)\Delta v(k)=u(b)v(b)-u(a)v(a)-\sum_{a\le k<b}v(k+1)\Delta u(k)$.

* **5.6. Integer-valued polynomials.** A polynomial $p\in\mathbb Q[x]$ takes
  integer values at all integers if and only if
  $p=\sum_kc_k\binom xk$ with integers $c_k$.

## 6. Hypergeometric summation

A **hypergeometric term** is a sequence $t_k$ with $t_{k+1}/t_k$ a rational
function of $k$. The generalized hypergeometric series is
$${}_pF_q\Bigl({a_1,\ldots,a_p\atop b_1,\ldots,b_q};z\Bigr)
=\sum_{k\ge0}\frac{(a_1)_k\cdots(a_p)_k}{(b_1)_k\cdots(b_q)_k}\frac{z^k}{k!},$$
where no $b_j$ is a nonpositive integer, or, when the series terminates,
$(b_j)_k\ne0$ for the $k$ that occur. It is a polynomial in $z$ when some
$a_i$ is a nonpositive integer.

* **6.1. Chu–Vandermonde.** For $n\in\mathbb N$,
  $${}_2F_1\Bigl({-n,\,b\atop c};1\Bigr)=\frac{(c-b)_n}{(c)_n},$$
  whenever $(c)_n\ne0$. This is the terminating case of Gauss's sum
  ${}_2F_1(a,b;c;1)=\frac{\Gamma(c)\Gamma(c-a-b)}{\Gamma(c-a)\Gamma(c-b)}$, valid for
  complex $a,b,c$ with $\mathop{\mathrm{Re}}(c-a-b)>0$ and $c\notin\{0,-1,-2,\ldots\}$.

* **6.2. Pfaff–Saalschütz.** For $n\in\mathbb N$,
  $${}_3F_2\Bigl({-n,\,a,\,b\atop c,\,1+a+b-c-n};1\Bigr)
  =\frac{(c-a)_n(c-b)_n}{(c)_n(c-a-b)_n},$$
  whenever the denominators on both sides are nonzero.

* **6.3. Gosper's algorithm.** Given a hypergeometric term $t_k$ over a field
  of characteristic $0$, Gosper's algorithm decides whether there is a
  hypergeometric term $z_k$ with $z_{k+1}-z_k=t_k$, and finds one if it exists.
  When $t_k\ne0$ for infinitely many $k$, every such $z_k$ is $R(k)t_k$ for a
  rational function $R$.

* **6.4. Zeilberger's creative telescoping.** A **proper hypergeometric
  term** has the form
  $F(n,k)=P(n,k)\frac{\prod_i(a_in+b_ik+c_i)!}{\prod_i(u_in+v_ik+w_i)!}z^k$ with
  a polynomial $P$, integers $a_i,b_i,u_i,v_i$, and constants $c_i,w_i,z$.
  For such $F(n,k)$ there are $J\ge0$, polynomials $a_0(n),\ldots,a_J(n)$, not all
  zero, and a rational function $R(n,k)$ such that, with $G=RF$,
  $$\sum_{j=0}^Ja_j(n)F(n+j,k)=G(n,k+1)-G(n,k).$$
  Consequently, when $F(n,\cdot)$ and $G(n,\cdot)$ have finite support for
  each $n$, the sum $f(n)=\sum_kF(n,k)$ satisfies $\sum_ja_j(n)f(n+j)=0$.

* **6.5. Wilf–Zeilberger pairs.** If $F(n+1,k)-F(n,k)=G(n,k+1)-G(n,k)$ for all
  integers $n\ge0$ and $k$, $G(n,k)\to0$ as $k\to\pm\infty$ for each $n$, and
  $\sum_kF(n,k)$ converges for each $n$, then $\sum_kF(n,k)$ is independent of
  $n$. In the WZ method $F$ is hypergeometric and $G=RF$ with a rational
  **certificate** $R$, so checking the identity reduces to a rational-function
  identity.

## 7. Stirling numbers

The two kinds of Stirling numbers are the connection coefficients between
ordinary powers and factorial powers.

* **7.1. Recurrences.** For $n\ge0$ and $k\ge1$,
  $$\left[{n+1\atop k}\right]=n\left[{n\atop k}\right]+\left[{n\atop k-1}\right],\qquad
  \left\{{n+1\atop k}\right\}=k\left\{{n\atop k}\right\}+\left\{{n\atop k-1}\right\}.$$

* **7.2. Connection with factorial powers.** For $n\in\mathbb N$,
  $$x^{\overline n}=\sum_k\left[{n\atop k}\right]x^k,\qquad
  x^{\underline n}=\sum_ks(n,k)x^k,$$
  $$x^n=\sum_k\left\{{n\atop k}\right\}x^{\underline k},\qquad
  x^n=\sum_k(-1)^{n-k}\left\{{n\atop k}\right\}x^{\overline k}.$$

* **7.3. Orthogonality.** For all $n,m\ge0$,
  $\sum_k\left\{{n\atop k}\right\}s(k,m)=\delta_{nm}$ and
  $\sum_ks(n,k)\left\{{k\atop m}\right\}=\delta_{nm}$. Equivalently, the
  matrices $(s(n,k))$ and $(\{{n\atop k}\})$ are mutually inverse.

* **7.4. Explicit formula.** For $n,k\ge0$,
  $$\left\{{n\atop k}\right\}=\frac1{k!}\sum_{j=0}^k(-1)^{k-j}\binom kjj^n,$$
  with $0^0=1$. In particular $k!\left\{{n\atop k}\right\}$ is the number of
  surjections from $[n]$ onto $[k]$.

* **7.5. Generating functions.** For $k\ge0$,
  $$\sum_n\left\{{n\atop k}\right\}\frac{x^n}{n!}=\frac{(e^x-1)^k}{k!},\qquad
  \sum_n\left[{n\atop k}\right]\frac{x^n}{n!}=\frac1{k!}\Bigl(\log\frac1{1-x}\Bigr)^k,$$
  $$\sum_n\left\{{n\atop k}\right\}x^n=\frac{x^k}{(1-x)(1-2x)\cdots(1-kx)}.$$
  The bivariate forms are $\sum_{n,k}\left[{n\atop k}\right]y^kx^n/n!=(1-x)^{-y}$ and
  $\sum_{n,k}\left\{{n\atop k}\right\}y^kx^n/n!=\exp(y(e^x-1))$.

* **7.6. Special values.** For $n\ge1$:
  $\left[{n\atop1}\right]=(n-1)!$, $\left[{n\atop2}\right]=(n-1)!\,H_{n-1}$ with
  $H_m=\sum_{j=1}^m1/j$, $\left\{{n\atop2}\right\}=2^{n-1}-1$, and
  $\left[{n\atop n-1}\right]=\left\{{n\atop n-1}\right\}=\binom n2$.

* **7.7. Power sums.** For $m\ge0$ and $n\ge0$,
  $$\sum_{0\le k<n}k^m=\sum_j\left\{{m\atop j}\right\}\frac{n^{\underline{j+1}}}{j+1}.$$

* **7.8. Duality.** Extend both kinds to all integers $n,k$ by the recurrences
  of 7.1 together with the value $1$ at $(0,0)$ and the value $0$ at $(n,0)$
  and $(0,k)$ for $n,k\ne0$. Then
  $\left[{n\atop k}\right]=\left\{{-k\atop -n}\right\}$ for all integers $n,k$.

* **7.9. Eulerian numbers.** The Eulerian number
  $\left\langle{n\atop k}\right\rangle$ counts permutations of $[n]$ with $k$
  descents. Worpitzky's identity is
  $x^n=\sum_k\left\langle{n\atop k}\right\rangle\binom{x+k}n$, and for $m\le n$,
  $m!\left\{{n\atop m}\right\}=\sum_k\left\langle{n\atop k}\right\rangle\binom k{n-m}$.
  For $d\ge1$,
  $$\sum_{m\ge0}m^dx^m=\frac{\sum_k\left\langle{d\atop k}\right\rangle x^{k+1}}{(1-x)^{d+1}}.$$

* **7.10. Binomial recurrences.** For $n,m\ge0$,
  $$\left\{{n+1\atop m+1}\right\}=\sum_k\binom nk\left\{{k\atop m}\right\},\qquad
  \left[{n+1\atop m+1}\right]=\sum_k\left[{n\atop k}\right]\binom km.$$

* **7.11. Stirling inversion and symmetric functions.** For sequences
  $(a_n)$, $(b_n)$: $b_n=\sum_k\left\{{n\atop k}\right\}a_k$ for all $n$ if and
  only if $a_n=\sum_ks(n,k)b_k$ for all $n$. With $h_j$ and $e_j$ the complete
  homogeneous and elementary symmetric polynomials,
  $\left\{{n\atop k}\right\}=h_{n-k}(1,2,\ldots,k)$ and
  $\left[{n\atop k}\right]=e_{n-k}(1,2,\ldots,n-1)$.

## 8. Bell numbers and Bell polynomials

* **8.1. Bell numbers.** $\varpi_n=\sum_k\left\{{n\atop k}\right\}$ is the number of
  set partitions of $[n]$. It satisfies
  $\varpi_{n+1}=\sum_{k=0}^n\binom nk\varpi_k$, has exponential generating
  function $\exp(e^x-1)$, and is given by Dobiński's formula
  $\varpi_n=e^{-1}\sum_{j\ge0}j^n/j!$, with $0^0=1$.

* **8.2. Touchard polynomials.** The polynomials
  $T_n(y)=\sum_k\left\{{n\atop k}\right\}y^k$ have exponential generating
  function $\exp(y(e^x-1))$ and are of binomial type:
  $T_n(y+z)=\sum_k\binom nkT_k(y)T_{n-k}(z)$. They satisfy
  $T_{n+1}(y)=y\sum_k\binom nkT_k(y)$.

* **8.3. Partial Bell polynomials.** For $n,k\ge0$, the partial Bell
  polynomial is
  $$B_{n,k}(x_1,x_2,\ldots)=\sum\frac{n!}{j_1!j_2!\cdots(1!)^{j_1}(2!)^{j_2}\cdots}
  x_1^{j_1}x_2^{j_2}\cdots,$$
  the sum over $j_1,j_2,\ldots\ge0$ with $\sum j_i=k$ and $\sum ij_i=n$. It is
  the sum over the partitions of $[n]$ into $k$ blocks of the product of
  $x_{|B|}$ over the blocks $B$, and
  $$\sum_{n\ge k}B_{n,k}\frac{t^n}{n!}=\frac1{k!}\Bigl(\sum_{m\ge1}x_m\frac{t^m}{m!}\Bigr)^k.$$
  It is homogeneous of degree $k$, and
  $B_{n,k}(abx_1,ab^2x_2,ab^3x_3,\ldots)=a^kb^nB_{n,k}(x_1,x_2,\ldots)$.

* **8.4. Special values.**
  $B_{n,k}(1,1,1,\ldots)=\left\{{n\atop k}\right\}$,
  $B_{n,k}(0!,1!,2!,\ldots)=\left[{n\atop k}\right]$,
  $B_{n,k}(1!,2!,3!,\ldots)=L(n,k)$, and
  $B_{n,k}(1,2,3,\ldots)=\binom nkk^{n-k}$, the number of idempotent maps of
  $[n]$ with image of size $k$, and
  $B_{n,k}(1^0,2^1,3^2,\ldots)=\binom{n-1}{k-1}n^{n-k}$, the number of rooted
  forests on $[n]$ with $k$ trees.

* **8.5. Faà di Bruno formula.** Let $f=\sum_nf_nt^n/n!$ and
  $g=\sum_{m\ge1}g_mt^m/m!$. Then $h=f\circ g$ has coefficients
  $$h_n=\sum_{k=0}^nf_kB_{n,k}(g_1,g_2,\ldots),$$
  and
  $B_{n,k}(h_1,h_2,\ldots)=\sum_jB_{n,j}(g_1,g_2,\ldots)\,B_{j,k}(f_1,f_2,\ldots)$.
  So the map $g\mapsto B(g)=[B_{n,k}(g)]_{n,k\ge1}$ turns composition into
  matrix multiplication in reverse order: $B(f\circ g)=B(g)B(f)$.

* **8.6. Complete Bell polynomials and cumulants.** The complete Bell
  polynomials $Y_n=\sum_kB_{n,k}$ satisfy
  $$\sum_{n\ge0}Y_n(x_1,\ldots,x_n)\frac{t^n}{n!}
  =\exp\Bigl(\sum_{m\ge1}x_m\frac{t^m}{m!}\Bigr),\qquad
  Y_{n+1}=\sum_{k=0}^n\binom nkx_{k+1}Y_{n-k}.$$
  If a sequence of moments $(\mu_n)$ with $\mu_0=1$ has exponential generating
  function $\exp K(t)$, $K=\sum\kappa_mt^m/m!$, then
  $\mu_n=Y_n(\kappa_1,\ldots,\kappa_n)$, and conversely
  $\kappa_n=\sum_k(-1)^{k-1}(k-1)!\,B_{n,k}(\mu_1,\mu_2,\ldots)$ for $n\ge1$.

* **8.7. Touchard congruence.** For every prime $p$ and $n\ge0$,
  $\varpi_{n+p}\equiv\varpi_n+\varpi_{n+1}\pmod p$.

## 9. Lah numbers, rising and falling factorials

* **9.1. Lah numbers.** For $n,k\ge1$,
  $$L(n,k)=\binom{n-1}{k-1}\frac{n!}{k!}.$$
  They satisfy $L(n+1,k)=(n+k)L(n,k)+L(n,k-1)$ for $n\ge0$, $k\ge1$.

* **9.2. Connection between rising and falling factorials.** For
  $n\in\mathbb N$,
  $$x^{\overline n}=\sum_kL(n,k)\,x^{\underline k},\qquad
  x^{\underline n}=\sum_k(-1)^{n-k}L(n,k)\,x^{\overline k}.$$
  Hence the matrices $(L(n,k))$ and $((-1)^{n-k}L(n,k))$ are mutually
  inverse, so that $((-1)^nL(n,k))$ is an involution, and
  $L(n,k)=\sum_j\left[{n\atop j}\right]\left\{{j\atop k}\right\}$.

* **9.3. Generating function.** For $k\ge0$,
  $$\sum_nL(n,k)\frac{x^n}{n!}=\frac1{k!}\Bigl(\frac x{1-x}\Bigr)^k.$$

* **9.4. Connection coefficients of factorial powers with steps.** For
  $h\in K$ let $(x|h)^{\underline n}=x(x-h)\cdots(x-(n-1)h)$, so that
  $(x|0)^{\underline n}=x^n$, $(x|1)^{\underline n}=x^{\underline n}$ and
  $(x|-1)^{\underline n}=x^{\overline n}$. Define $C^{h,g}_{n,k}$ by
  $(x|h)^{\underline n}=\sum_kC^{h,g}_{n,k}(x|g)^{\underline k}$. Then
  $$\sum_nC^{h,g}_{n,k}\frac{t^n}{n!}=\frac1{k!}\Bigl(\frac{(1+ht)^{g/h}-1}g\Bigr)^k$$
  for $g,h\ne0$, read as $\frac1{k!}(\log(1+ht)/h)^k$ when $g=0$ and as
  $\frac1{k!}((e^{gt}-1)/g)^k$ when $h=0$. The pairs
  $(h,g)=(1,0),(0,1),(-1,0),(0,-1)$ give the four expansions of 7.2, and
  $(-1,1),(1,-1)$ give the two of 9.2.

## 10. Integer partitions

Write $(a;q)_n=\prod_{i=0}^{n-1}(1-aq^i)$ and $(a;q)_\infty=\prod_{i\ge0}(1-aq^i)$,
and $p(n)$ for the number of partitions of $n$.

* **10.1. Generating products.**
  $\sum_np(n)q^n=\prod_{k\ge1}(1-q^k)^{-1}$. More generally, partitions with
  parts in a set $S$ have generating function $\prod_{k\in S}(1-q^k)^{-1}$,
  and partitions into distinct parts in $S$ have $\prod_{k\in S}(1+q^k)$.
  Conjugation shows that partitions into at most $m$ parts and partitions with
  largest part at most $m$ are equinumerous, with generating function
  $1/(q;q)_m$.

* **10.2. Euler and Glaisher.** The number of partitions of $n$ into distinct
  parts equals the number into odd parts. More generally, for $d\ge2$, the
  number of partitions of $n$ with no part divisible by $d$ equals the number in
  which no part appears $d$ or more times.

* **10.3. Pentagonal number theorem.**
  $$\prod_{k\ge1}(1-q^k)=\sum_{j\in\mathbb Z}(-1)^jq^{j(3j-1)/2}.$$
  Hence $p(n)=\sum_{j\ne0}(-1)^{j+1}p\bigl(n-j(3j-1)/2\bigr)$ for $n\ge1$,
  with $p(m)=0$ for $m<0$.

* **10.4. Jacobi triple product.** As formal series in $q$ with coefficients
  Laurent polynomials in $z$,
  $$\prod_{n\ge1}(1-q^{2n})(1+zq^{2n-1})(1+z^{-1}q^{2n-1})=\sum_{n\in\mathbb Z}z^nq^{n^2}.$$

* **10.5. Gaussian binomial coefficients.** For $0\le k\le n$,
  $$\binom nk_q=\frac{(q;q)_n}{(q;q)_k(q;q)_{n-k}}$$
  is a polynomial in $q$ with nonnegative integer coefficients, equal to
  $\sum_\lambda q^{|\lambda|}$ over the partitions $\lambda$ fitting in a
  $k\times(n-k)$ rectangle. It satisfies
  $\binom nk_q=\binom{n-1}{k-1}_q+q^k\binom{n-1}k_q$ and
  $$\prod_{i=0}^{n-1}(1+q^it)=\sum_{k=0}^nq^{k(k-1)/2}\binom nk_qt^k.$$

* **10.6. $q$-binomial theorem and Euler's identities.** As formal series in
  $z$ and $q$,
  $$\sum_{n\ge0}\frac{(a;q)_n}{(q;q)_n}z^n=\frac{(az;q)_\infty}{(z;q)_\infty},\qquad
  \sum_{n\ge0}\frac{z^n}{(q;q)_n}=\frac1{(z;q)_\infty},\qquad
  \sum_{n\ge0}\frac{q^{n(n-1)/2}z^n}{(q;q)_n}=(-z;q)_\infty.$$

* **10.7. Rogers–Ramanujan identities.**
  $$\sum_{n\ge0}\frac{q^{n^2}}{(q;q)_n}=\prod_{n\ge0}\frac1{(1-q^{5n+1})(1-q^{5n+4})},\qquad
  \sum_{n\ge0}\frac{q^{n^2+n}}{(q;q)_n}=\prod_{n\ge0}\frac1{(1-q^{5n+2})(1-q^{5n+3})}.$$
  Combinatorially, the partitions of $n$ into parts differing by at least $2$
  are equinumerous with the partitions of $n$ into parts congruent to $\pm1$
  modulo $5$, and those in which in addition every part is at least $2$ with
  partitions into parts congruent to $\pm2$ modulo $5$.

* **10.8. Divisor sums.** With $\sigma(k)$ the sum of the divisors of $k$,
  $np(n)=\sum_{k=1}^n\sigma(k)\,p(n-k)$ for $n\ge1$. This is the logarithmic
  derivative of the product in 10.1.

* **10.9. Self-conjugate partitions and Durfee squares.** The number of
  self-conjugate partitions of $n$ equals the number of partitions of $n$ into
  distinct odd parts, with generating function $\prod_{i\ge1}(1+q^{2i-1})$.
  Classifying partitions by the side of their Durfee square gives
  $$\frac1{(q;q)_\infty}=\sum_{k\ge0}\frac{q^{k^2}}{(q;q)_k^2}.$$

* **10.10. Compositions.** For $n\ge1$, the number of compositions of $n$ into
  $k$ positive parts is $\binom{n-1}{k-1}$, and the total number is $2^{n-1}$.

## 11. Finite operator calculus, Appell and Sheffer sequences

Throughout this section $K$ is a field of characteristic $0$ and operators act
on $K[x]$. A **polynomial sequence** $(p_n)_{n\ge0}$ has $\deg p_n=n$. Write
$D$ for the derivative, $E^a$ for the shift $p(x)\mapsto p(x+a)$, and
$\Delta=E^1-I$.

* **11.1. Shift-invariant operators.** A linear operator $T$ is
  shift-invariant if $TE^a=E^aT$ for all $a\in K$. Every shift-invariant
  operator is $T=f(D)$ for a unique $f\in K[[t]]$, namely
  $f(t)=\sum_k(Tx^k)(0)\,t^k/k!$, and $T\mapsto f$ is an isomorphism from the
  algebra of shift-invariant operators onto $K[[t]]$. In particular
  $E^a=e^{aD}$ and $\Delta=e^D-1$.

* **11.2. Delta operators and basic sequences.** A **delta operator** is a
  shift-invariant $Q$ with $Qx$ a nonzero constant; equivalently $Q=f(D)$ with
  $f(0)=0$ and $f'(0)\ne0$. Each delta operator has a unique **basic sequence**:
  a polynomial sequence with $p_0=1$, $p_n(0)=0$ for $n\ge1$, and
  $Qp_n=np_{n-1}$. The pairs $D\leftrightarrow x^n$,
  $\Delta\leftrightarrow x^{\underline n}$,
  $I-E^{-1}\leftrightarrow x^{\overline n}$,
  $DE^a\leftrightarrow x(x-an)^{n-1}$ (Abel), and
  $\log(I+D)\leftrightarrow T_n(x)$ (Touchard) are examples.

* **11.3. Sequences of binomial type.** A polynomial sequence is of binomial
  type if $p_n(x+y)=\sum_k\binom nkp_k(x)p_{n-k}(y)$ for all $n$. It is of
  binomial type if and only if it is the basic sequence of a delta operator
  $Q=f(D)$, and then
  $$\sum_{n\ge0}p_n(x)\frac{t^n}{n!}=\exp(x\,\bar f(t)),$$
  where $\bar f$ is the compositional inverse of $f$.

* **11.4. Expansion theorem.** If $Q$ is a delta operator with basic sequence
  $(p_n)$, every shift-invariant operator is
  $T=\sum_{k\ge0}\frac{(Tp_k)(0)}{k!}Q^k$.

* **11.5. Transfer formula.** If $Q=DP$ with $P$ an invertible shift-invariant
  operator, the basic sequence of $Q$ is $p_0=1$ and
  $p_n(x)=xP^{-n}x^{n-1}=Q'P^{-n-1}x^n$ for $n\ge1$, where $T'=Tx-xT$ is the
  Pincherle derivative. The basic sequence also satisfies the recurrence
  $p_{n+1}=x(Q')^{-1}p_n$.

* **11.6. Sheffer sequences.** A polynomial sequence $(s_n)$ is a **Sheffer
  sequence** for the delta operator $Q=f(D)$ if
  $$\sum_{n\ge0}s_n(x)\frac{t^n}{n!}=A(t)\exp(x\,\bar f(t))$$
  for some $A\in K[[t]]$ with $A(0)\ne0$. Equivalently, $s_n=S^{-1}p_n$ for an
  invertible shift-invariant $S=s(D)$, where $(p_n)$ is the basic sequence of
  $Q$, and then $A(t)=1/s(\bar f(t))$. A polynomial sequence with
  $Qs_n=ns_{n-1}$ for all $n\ge1$ is a Sheffer sequence for $Q$. Sheffer sequences satisfy
  $s_n(x+y)=\sum_k\binom nks_k(x)p_{n-k}(y)$.

* **11.7. Appell sequences.** A polynomial sequence is an **Appell sequence**
  if $s_n'=ns_{n-1}$ for all $n\ge1$; these are the Sheffer sequences for $D$.
  Equivalently $\sum s_n(x)t^n/n!=A(t)e^{xt}$ with $A(0)\ne0$, or
  $s_n(x)=\sum_k\binom nks_k(0)x^{n-k}$ for all $n$. Under umbral composition
  the Appell sequences form a group isomorphic to the multiplicative group of
  series with nonzero constant term. The Bernoulli and Euler polynomials
  and the Hermite polynomials $\mathit{He}_n$ in the probabilists'
  normalization are Appell sequences with $A(t)=t/(e^t-1)$, $2/(e^t+1)$ and
  $e^{-t^2/2}$.

* **11.8. Connection constants.** Let $(p_n)$ and $(q_n)$ be of binomial type
  with delta operators $f(D)$ and $h(D)$. Then
  $p_n(x)=\sum_kc_{n,k}q_k(x)$ with
  $$\sum_{n\ge k}c_{n,k}\frac{t^n}{n!}=\frac1{k!}\bigl(h(\bar f(t))\bigr)^k.$$
  The Stirling numbers of both kinds and the Lah numbers arise in this way
  from the pairs among $x^n$, $x^{\underline n}$ and $x^{\overline n}$.

* **11.9. Abel identities.** The Abel polynomials $A_n(x;z)=x(x-zn)^{n-1}$,
  with $A_0=1$, are the basic sequence of $DE^z$ and are of binomial type:
  $$(x+y)(x+y-zn)^{n-1}=\sum_k\binom nkx(x-zk)^{k-1}y(y-z(n-k))^{n-k-1}.$$
  Abel's identity
  $$(x+y)^n=\sum_k\binom nkx(x-kz)^{k-1}(y+kz)^{n-k},$$
  with $y^n$ as the term $k=0$, is the Sheffer identity of 11.6 for the Sheffer
  sequence $(x-nz)^n$ of $DE^z$, with $y$ replaced by $y+nz$.

* **11.10. Classical umbral calculus.** Umbral notation replaces $a_n$ by
  $\alpha^n$ for an umbra $\alpha$ and a linear evaluation functional on
  polynomials in umbrae. In this notation the Bernoulli numbers are determined
  by $B_0=1$ and $(B+1)^n=B^n$ for $n\ge2$, and the Bernoulli polynomials by
  $B_n(x)=(B+x)^n$.

* **11.11. Umbral composition.** If $r_n(x)=\sum_ka_{n,k}x^k$ and $(s_n)$
  are polynomial sequences, their umbral composition is
  $r_n(\mathbf s)=\sum_ka_{n,k}s_k(x)$. If $(r_n)$ has exponential generating
  function $g(t)e^{xf(t)}$ and $(s_n)$ has $h(t)e^{xl(t)}$, then
  $(r_n(\mathbf s))$ has $g(t)\,h(f(t))\,e^{xl(f(t))}$. Sheffer sequences form a
  group under umbral composition, and sequences of binomial type form a
  subgroup.

## 12. Riordan arrays

* **12.1. Riordan arrays.** For $d,h\in K[[t]]$ with $d(0)$ a unit,
  $h(0)=0$ and $h'(0)$ a unit, the **Riordan array** $(d,h)$ is the infinite
  lower triangular matrix with entries $d_{n,k}=[t^n]\,d(t)h(t)^k$. For every
  sequence $(a_k)$ with generating function $A$,
  $$\sum_kd_{n,k}a_k=[t^n]\,d(t)A(h(t)).$$

* **12.2. Riordan group.** Riordan arrays form a group under matrix
  multiplication, with
  $(d,h)(e,g)=(d\cdot(e\circ h),\,g\circ h)$, identity $(1,t)$, and
  $(d,h)^{-1}=(1/(d\circ\bar h),\,\bar h)$. The arrays $(d,t)$ form the Appell
  subgroup, isomorphic to the multiplicative group of $d$; the arrays $(1,h)$
  form the Lagrange subgroup. Since $(1,h)(1,g)=(1,g\circ h)$, the map
  $h\mapsto(1,\bar h)$ is an isomorphism from the composition group onto the
  Lagrange subgroup.

* **12.3. A- and Z-sequences.** Let $K$ be nontrivial. A lower triangular
  matrix with invertible diagonal is a Riordan array if and only if there is a sequence $(a_j)$ with
  $a_0\ne0$ such that $d_{n+1,k+1}=\sum_{j\ge0}a_jd_{n,k+j}$ for all
  $n,k\ge0$. Such an array also has a unique sequence $(z_j)$ with
  $d_{n+1,0}=\sum_{j\ge0}z_jd_{n,j}$. With $A=\sum a_jt^j$ and
  $Z=\sum z_jt^j$, $h=tA(h)$ and $d=d(0)/(1-tZ(h))$.

* **12.4. Examples.** Pascal's triangle is
  $\bigl(\tfrac1{1-t},\tfrac t{1-t}\bigr)$, with inverse the signed Pascal
  triangle $\bigl(\tfrac1{1+t},\tfrac t{1+t}\bigr)$. With $C(t)$ the Catalan
  generating function, $(C(t),tC(t))$ has entries
  $\frac{k+1}{n+1}\binom{2n-k}n$ (the Catalan triangle).

* **12.5. Exponential Riordan arrays.** For $g,f\in K[[t]]$ with $g(0)$ a
  unit, $f(0)=0$ and $f'(0)$ a unit, the exponential Riordan array $[g,f]$
  has entries $n!\,[t^n]\,g(t)f(t)^k/k!$. These arrays form a group
  under multiplication with the same law as in 12.2. Pascal's triangle is
  $[e^t,t]$, the Stirling arrays are $[1,e^t-1]$ and $[1,\log(1-t)^{-1}]$, and
  the Lah array is $[1,t/(1-t)]$. The row polynomials
  $s_n(x)=\sum_kd_{n,k}x^k$ of $[g,f]$ form the Sheffer sequence for the
  delta operator $\bar f(D)$ with $\sum s_n(x)t^n/n!=g(t)e^{xf(t)}$, and this correspondence is an isomorphism
  between the exponential Riordan group and the group of Sheffer sequences
  under umbral composition.

* **12.6. Lagrange inversion through the Riordan group.** For
  $f\in tK[[t]]$ with $f'(0)$ a unit, the inverse of $(1,f)$ is $(1,\bar f)$,
  and comparing entries gives, for $1\le k\le n$,
  $$[t^n]\,\bar f(t)^k=\frac kn[t^{n-k}]\Bigl(\frac t{f(t)}\Bigr)^n.$$

## 13. Bernoulli numbers and polynomials

* **13.1. Definition.** The Bernoulli polynomials and numbers are defined by
  $$\frac{te^{xt}}{e^t-1}=\sum_{n\ge0}B_n(x)\frac{t^n}{n!},\qquad B_n=B_n(0).$$
  Thus $B_0=1$, $B_1=-\frac12$, $B_2=\frac16$, $B_4=-\frac1{30}$, and
  $B_{2n+1}=0$ for $n\ge1$. The numbers satisfy
  $\sum_{k=0}^{n}\binom{n+1}kB_k=0$ for $n\ge1$.

* **13.2. Appell property.** $B_n(x)=\sum_k\binom nkB_kx^{n-k}$,
  $B_n'(x)=nB_{n-1}(x)$ for $n\ge1$, and
  $B_n(x+h)=\sum_k\binom nkB_k(x)h^{n-k}$. Also $\int_0^1B_n(x)\,dx=0$ for
  $n\ge1$ and $\int_x^{x+1}B_n(t)\,dt=x^n$.

* **13.3. Difference equation and symmetry.** For $n\ge1$,
  $B_n(x+1)-B_n(x)=nx^{n-1}$, and for $n\ge0$ $B_n(1-x)=(-1)^nB_n(x)$. Hence $B_n(1)=B_n$
  for $n\ne1$, and $B_n(\frac12)=-(1-2^{1-n})B_n$.

* **13.4. Power sums.** For $n\ge0$ and $m\ge1$,
  $$\sum_{k=0}^{m-1}k^n=\frac{B_{n+1}(m)-B_{n+1}}{n+1}
  =\frac1{n+1}\sum_{k=0}^n\binom{n+1}kB_km^{n+1-k},$$
  with $0^0=1$.

* **13.5. Multiplication theorem.** For integers $m\ge1$ and $n\ge0$,
  $$B_n(mx)=m^{n-1}\sum_{k=0}^{m-1}B_n\Bigl(x+\frac km\Bigr).$$

* **13.6. Stirling numbers.** For $n\ge0$,
  $$B_n=\sum_{k=0}^n\frac{(-1)^kk!}{k+1}\left\{{n\atop k}\right\}.$$

* **13.7. Higher-order Bernoulli polynomials.** For $a\in K$ define
  $B_n^{(a)}(x)$ by
  $\bigl(t/(e^t-1)\bigr)^ae^{xt}=\sum B_n^{(a)}(x)t^n/n!$. Then
  $B_n^{(a+b)}(x+y)=\sum_k\binom nkB_k^{(a)}(x)B_{n-k}^{(b)}(y)$, and
  $B_n^{(n+1)}(x)=(x-1)(x-2)\cdots(x-n)$.

* **13.8. Zeta values.** For $n\ge1$,
  $$\zeta(2n)=\frac{(-1)^{n+1}(2\pi)^{2n}}{2\,(2n)!}B_{2n},\qquad
  \zeta(1-2n)=-\frac{B_{2n}}{2n}.$$
  In particular $(-1)^{n+1}B_{2n}>0$.

* **13.9. Von Staudt–Clausen.** For $n\ge1$,
  $B_{2n}+\sum_{p\ \mathrm{prime},\ (p-1)\mid2n}\frac1p$ is an integer.

* **13.10. Fourier series.** For $n\ge2$ and $0\le x\le1$, and for $n=1$ and
  $0<x<1$,
  $$B_n(x)=-\frac{2\,n!}{(2\pi)^n}\sum_{k\ge1}\frac{\cos(2\pi kx-\frac12n\pi)}{k^n}.$$

* **13.11. Euler–Maclaurin formula.** Let $a<n$ be integers, $m\ge1$, and
  $f$ have a continuous $2m$-th derivative on $[a,n]$. With
  $\widetilde B_k(x)=B_k(x-\lfloor x\rfloor)$,
  $$\sum_{j=a}^nf(j)=\int_a^nf(x)\,dx+\frac{f(a)+f(n)}2
  +\sum_{s=1}^{m-1}\frac{B_{2s}}{(2s)!}\bigl(f^{(2s-1)}(n)-f^{(2s-1)}(a)\bigr)
  +\int_a^n\frac{B_{2m}-\widetilde B_{2m}(x)}{(2m)!}f^{(2m)}(x)\,dx.$$
  For a polynomial $f$ of degree less than $2m$ the remainder vanishes.

## 14. Euler numbers and polynomials

* **14.1. Definition.** The Euler polynomials and numbers are defined by
  $$\frac{2e^{xt}}{e^t+1}=\sum_{n\ge0}E_n(x)\frac{t^n}{n!},\qquad
  \mathop{\mathrm{sech}}t=\sum_{n\ge0}E_n\frac{t^n}{n!},$$
  so that $E_n=2^nE_n(\frac12)$. Thus $E_0=1$, $E_2=-1$, $E_4=5$, and
  $E_{2n+1}=0$; all $E_n$ are integers.

* **14.2. Appell property, difference equation and symmetry.**
  $E_n'(x)=nE_{n-1}(x)$ for $n\ge1$, $E_n(x+1)+E_n(x)=2x^n$, and
  $E_n(1-x)=(-1)^nE_n(x)$. Moreover
  $E_n(x)=\sum_k\binom nk\frac{E_k}{2^k}\bigl(x-\tfrac12\bigr)^{n-k}$.

* **14.3. Alternating power sums.** For $n\ge1$ and $m\ge1$,
  $$\sum_{k=1}^m(-1)^{m-k}k^n=\frac{E_n(m+1)+(-1)^mE_n(0)}2.$$

* **14.4. Relation to Bernoulli polynomials.** For $n\ge1$,
  $$E_{n-1}(x)=\frac{2^n}n\Bigl(B_n\Bigl(\frac{x+1}2\Bigr)-B_n\Bigl(\frac x2\Bigr)\Bigr),\qquad
  E_{n-1}(0)=-\frac{2(2^n-1)}nB_n.$$

* **14.5. Multiplication theorem.** For odd $m\ge1$ and $n\ge0$,
  $$E_n(mx)=m^n\sum_{k=0}^{m-1}(-1)^kE_n\Bigl(x+\frac km\Bigr).$$

* **14.6. Alternating permutations.** Let $A_n$ be the number of
  permutations $w$ of $[n]$ with $w_1>w_2<w_3>\cdots$. Then
  $$\sum_{n\ge0}A_n\frac{x^n}{n!}=\sec x+\tan x.$$
  Hence $A_{2n}=(-1)^nE_{2n}$, and the tangent numbers are
  $A_{2n-1}=(-1)^{n-1}2^{2n}(2^{2n}-1)B_{2n}/(2n)$ for $n\ge1$.

* **14.7. Dirichlet beta values.** For $n\ge0$,
  $$\sum_{k\ge0}\frac{(-1)^k}{(2k+1)^{2n+1}}=\frac{(-1)^nE_{2n}\,\pi^{2n+1}}{4^{n+1}(2n)!}.$$

## 15. Catalan numbers and tree series

* **15.1. Catalan numbers.** The Catalan numbers
  $C_n=\frac1{n+1}\binom{2n}n=\binom{2n}n-\binom{2n}{n+1}$ satisfy $C_0=1$ and
  $C_{n+1}=\sum_{k=0}^nC_kC_{n-k}$. Their generating function $C(x)$ is the
  unique series with $C=1+xC^2$, and
  $$C(x)=\frac{1-\sqrt{1-4x}}{2x}=\frac1{1-xC(x)}.$$

* **15.2. Catalan families.** For $n\ge0$, $C_n$ counts: Dyck paths of
  length $2n$; binary trees with $n$ internal vertices; plane trees with $n+1$
  vertices; triangulations of a convex $(n+2)$-gon; noncrossing partitions of
  $[n]$; permutations of $[n]$ avoiding the pattern $231$; ballot sequences of
  $n$ terms $+1$ and $n$ terms $-1$ with nonnegative partial sums; and standard
  Young tableaux of shape $(n,n)$.

* **15.3. Ballot numbers and Narayana numbers.** For $a>b\ge0$, the number of
  sequences of $a$ terms $+1$ and $b$ terms $-1$ with all partial sums positive
  is $\frac{a-b}{a+b}\binom{a+b}a$. For $n\ge1$ and
  $1\le k\le n$, the Narayana numbers $N(n,k)=\frac1n\binom nk\binom n{k-1}$
  count Dyck paths of length $2n$ with $k$ peaks, and
  $\sum_{k=1}^nN(n,k)=C_n$.

* **15.4. Fuss–Catalan numbers.** For $s\ge1$ let $C_s(x)$ be the series with
  $C_s=1+xC_s^s$. Then $[x^0]C_s(x)^r=1$ and, for real $r$ and
  $n\ge1$,
  $$[x^n]\,C_s(x)^r=\frac rn\binom{sn+r-1}{n-1},$$
  a polynomial in $r$; when $sn+r\ne0$ this equals $\frac r{sn+r}\binom{sn+r}n$. The number of $s$-ary trees with $n$
  internal vertices is $\frac1{(s-1)n+1}\binom{sn}n$.

* **15.5. Plane trees and Lagrange inversion.** Let
  $\varphi(x)=\sum_k\varphi_kx^k$ and $f=x\varphi(f)$. Then $[x^n]f$ is the
  sum over plane trees with $n$ vertices of $\prod_v\varphi_{\deg^+v}$, where
  $\deg^+v$ is the number of children. The number of plane trees with $n_i$
  vertices of out-degree $i$, where $\sum_in_i=n$ and $\sum_i(1-i)n_i=1$, is
  $\frac1n\binom n{n_0,n_1,\ldots}$.

* **15.6. Labelled trees.** For $n\ge1$, there are $n^{n-2}$ trees on the
  vertex set $[n]$ (Cayley) and $n^{n-1}$ rooted trees. The tree function
  $T(x)=\sum_{n\ge1}n^{n-1}x^n/n!$ satisfies $T=xe^T$. For $n\ge2$ and
  $d_1,\ldots,d_n\ge1$ with $\sum_i(d_i-1)=n-2$, the number of trees on $[n]$
  in which vertex $i$ has degree $d_i$ is $\binom{n-2}{d_1-1,\ldots,d_n-1}$. The number of
  rooted forests on $[n]$ with $k$ trees is $\binom{n-1}{k-1}n^{n-k}$, and
  the number whose roots are $1,\ldots,k$ is $kn^{n-k-1}$.

* **15.7. Unlabelled trees (Pólya, Otter).** The generating function $t(x)$
  of unlabelled rooted trees by vertices satisfies
  $$t(x)=x\exp\Bigl(\sum_{k\ge1}\frac{t(x^k)}k\Bigr),$$
  and that of unlabelled free trees is
  $t(x)-\frac12\bigl(t(x)^2-t(x^2)\bigr)$.

## 16. Coefficient asymptotics

Here generating functions are analytic at $0$, and $f_n=[z^n]f(z)$.

* **16.1. Exponential growth.** If $f$ has radius of convergence $R>0$, then
  $\limsup_n|f_n|^{1/n}=1/R$. If the $f_n$ are nonnegative and $R<\infty$, then
  $z=R$ is a singularity of $f$ (Pringsheim).

* **16.2. Meromorphic functions.** If $f$ is meromorphic in $|z|\le R$ and
  analytic on $|z|=R$ and at $0$, with poles $\alpha_1,\ldots,\alpha_m$ in
  $|z|<R$ of orders $r_1,\ldots,r_m$, then
  $f_n=\sum_j\Pi_j(n)\alpha_j^{-n}+O(R^{-n})$ with polynomials $\Pi_j$ of
  degree $r_j-1$.

* **16.3. Singularity analysis.** For complex
  $\alpha\notin\{0,-1,-2,\ldots\}$,
  $[z^n](1-z)^{-\alpha}\sim n^{\alpha-1}/\Gamma(\alpha)$. If $\alpha$ is real
  and $f$ is analytic in a
  $\Delta$-domain at $1$ and $f(z)=O\bigl((1-z)^{-\alpha}\bigr)$ as $z\to1$ in
  that domain, then $f_n=O(n^{\alpha-1})$; the same holds with $o$ in place of
  $O$, and $f(z)\sim(1-z)^{-\alpha}$ gives $f_n\sim n^{\alpha-1}/\Gamma(\alpha)$.

* **16.4. Implicit tree functions.** Let $\varphi$ be analytic at $0$ with
  nonnegative coefficients, $\varphi(0)\ne0$, $\varphi$ not affine, and suppose
  $\tau\varphi'(\tau)=\varphi(\tau)$ has a solution $\tau$ strictly inside the
  disc of convergence of $\varphi$. If $\varphi$ is aperiodic, the solution $y$
  of $y=z\varphi(y)$ satisfies
  $$[z^n]y\sim\sqrt{\frac{\varphi(\tau)}{2\varphi''(\tau)}}\,
  \frac{\rho^{-n}}{\sqrt\pi\,n^{3/2}},\qquad\rho=\frac\tau{\varphi(\tau)}.$$
  For example $C_n\sim4^n/(\sqrt\pi\,n^{3/2})$ and
  $n^{n-1}/n!\sim e^n/(\sqrt{2\pi}\,n^{3/2})$.

* **16.5. Stirling's formula.** As $n\to\infty$, for each $m\ge1$,
  $$\log n!=n\log n-n+\tfrac12\log(2\pi n)
  +\sum_{k=1}^{m-1}\frac{B_{2k}}{2k(2k-1)n^{2k-1}}+O(n^{1-2m}).$$

* **16.6. Partitions.** $p(n)\sim\dfrac1{4n\sqrt3}\exp\bigl(\pi\sqrt{2n/3}\bigr)$
  (Hardy–Ramanujan).

## Reference guide

The [bibliography](COMB-bib.md) lists the main texts, monographs and surveys.
Locators use the printed pagination of the copies in `References/`, and DLMF
equation numbers, which the printed *NIST Handbook of Mathematical Functions*
shares. Stanley EC1 and EC2 are the second editions of *Enumerative
Combinatorics*, volumes 1 (2012) and 2 (2024). Graham–Knuth–Patashnik is the
second edition of *Concrete Mathematics*. Charalambides 2002 is *Enumerative
Combinatorics*, and Charalambides 2005 is *Combinatorial Methods in Discrete
Distributions*. Riordan is *An Introduction to Combinatorial Analysis*, cited
from the Princeton reprint. Boas–Buck is the 1964 second corrected printing.
Arakawa–Ibukiyama–Kaneko use the convention $B_1=+\frac12$; their formulas
differ from the ones above by the corresponding signs. Comtet, Charalambides
and DLMF write the signed Stirling numbers of the first kind, and Comtet,
Riordan and Charalambides the signed Lah numbers. Andrews' *The Theory of
Partitions* has no local copy, and section 10 is located in other sources.

### 1. Formal power series

Item 1.1 is Goulden–Jackson, 1.1.1 and 1.1.3, pp. 1–2 (R[[x]] has zero divisors if and only if R does; summable families and infinite products), together with Comtet, §1.12, Definitions B and C, pp. 38–39 (the additivity ω(fg) = ω(f) + ω(g) of the order on p. 38), Stanley EC1, Propositions 1.1.8 and 1.1.9, p. 7, and Sambale, Lemma 2.2, p. 5 (integral domain, inf(αβ) = inf(α) + inf(β) in the proof, p. 6), Theorem 2.9, p. 8, and Lemma 2.10, p. 9, with the remark on p. 9 that K[[X]] is the completion of K[X]. The formal topology and the completeness are also in Flajolet–Sedgewick, Appendix A.5, pp. 730–731, and Lando, §1.6, p. 13; Kauers–Paule, Theorems 2.1, 2.2, p. 18, and 2.7, p. 28.

Item 1.2 is Sambale, Lemma 2.5(i), p. 7, with the preceding remark that K[[X]] is a discrete valuation ring with maximal ideal (X), and Goulden–Jackson, 1.1.4, p. 3 (multiplicative inverse exists if and only if f(0)⁻¹ exists, R commutative). See also Stanley EC1, p. 5 (inverse criterion; C[[x]] a principal ideal domain whose ideals are (xⁿ)), Aigner, §2.1, p. 54, Kauers–Paule, Theorem 2.4, p. 21, and Lando, §1.6, p. 13 (ideals Iₖ = sᵏC[[s]], local algebra). The geometric series is Sambale, Example 2.6(i), p. 7, and Stanley EC1, Example 1.1.5, p. 5.

Item 1.3 is Goulden–Jackson, 1.1.5, pp. 3–4 (product rule, chain rule, Dₓf⁻ⁿ = −nf⁻ⁿ⁻¹Dₓf, uniqueness (3) in characteristic zero, formal integral (4) and (7)), Sambale, Definition 3.7, p. 13, and Lemma 3.9, p. 14 (sum, product, quotient and chain rules), Stanley EC1, p. 8, and Kauers–Paule, Theorem 2.3, p. 20.

Item 1.4 is Goulden–Jackson, 1.1.4, p. 2 (composition is admissible when the substituted series have zero constant term; associativity), Sambale, Definition 3.1, p. 10, and Lemma 3.3, p. 11 (homomorphism property (3.2) and associativity (3.3)), with the chain rule in Lemma 3.9, p. 14. See also Stanley EC1, p. 8, Kauers–Paule, Theorem 2.6, p. 26, and Comtet, §1.12, Theorem C, p. 40.

Item 1.5 is Stanley EC2, Proposition 5.4.1, pp. 37–38, Sambale, Theorem 3.4, p. 11 (K[[X]]° = (X) \ (X²) is a group under composition), and Goulden–Jackson, 1.1.4, p. 3 (compositional inverse of f = xg with g(0) invertible). See also Lando, Theorem 1.8, p. 9, and Problems 1.4 and 1.5, p. 14, and Aigner, §2.1, p. 55.

Item 1.6 is Sambale, Lemma 3.6, p. 12 (exp(Σαₖ) = ∏exp(αₖ)), Example 3.11, p. 15 (log(1+X) is the reverse of exp(X) − 1), and Lemma 3.12, p. 15, together with Goulden–Jackson, 1.1.6 (4)–(6), p. 5 (Dₓ log f = f⁻¹Dₓf, log(exp x) = x, exp log(1−x)⁻¹ = (1−x)⁻¹). See also Comtet, §1.12, p. 40, Flajolet–Sedgewick, Appendix A.5, p. 731, Stanley EC1, Example 1.1.11, p. 9, and Aigner, §2.1, p. 57.

Item 1.7 is Sambale, Definition 3.14, p. 16 ((1+α)ᶜ = exp(c log(1+α)), (1+α)ᶜ(1+α)ᵈ = (1+α)ᶜ⁺ᵈ, uniqueness of the k-th root with constant term 1), and Theorem 4.1, p. 17 (Newton's binomial theorem), together with Goulden–Jackson, 1.1.6 (3), (9), (11) and (12), pp. 5–6, and 1.1.9, p. 9 (unique n-th root with prescribed constant term). See also Stanley EC1, Example 1.1.10, p. 8, and Comtet, §1.12, p. 37.

Item 1.8: the linear case is Goulden–Jackson, 1.1.5 (3), p. 4, with the worked Riccati equation in 1.1.8, p. 8, and Stanley EC1, Example 1.1.11, p. 9 (G′ = F′/F, F = exp G). The existence and uniqueness statement for Dy = F(x, y) is Lando, Theorem 5.10, p. 82, for F polynomial in y and arbitrary initial value; the version with F ∈ K[[x, y]] and y(0) = 0 was not located in the local references.

Item 1.9 is Sambale, §8, p. 49 (units of K[[X₁, …, Xₙ]]), and Theorem 9.7, p. 60 (inverse function theorem: K[[X₁, …, Xₙ]]° is a group under composition and α ↦ J(α)(0) is an epimorphism onto GL(n, K)). Substitution in several variables is Comtet, §1.12, Theorem C, p. 40, and Goulden–Jackson, 1.1.4 (1), p. 2; see also Kauers–Paule, §2.5, p. 33.

Item 1.10 is Kauers–Paule, Theorem 2.9, p. 33.

### 2. Formal Laurent series, residues, and algebraic and D-finite series

Item 2.1 is Sambale, Definition 7.1 and Theorem 7.2, p. 43 (K((X)) is the field of fractions of K[[X]]), with the remark on p. 44 that K[[X]] is the valuation ring of K((X)), and Stanley EC2, p. 175 (K((x)) = K[[x]][1/x]). See also Goulden–Jackson, 1.1.11, pp. 11–12 (valuation, inverse), and Comtet, §1.12 (VI), p. 43.

Item 2.2 is Goulden–Jackson, Proposition 1.2.1, p. 15, and Sambale, Definition 7.3 and Lemma 7.4(i), p. 44. The remark that x⁻¹ is not a derivative is Goulden–Jackson, p. 12; Gessel, p. 215, uses that the residue of a derivative vanishes.

Item 2.3 is Sambale, Lemma 7.4(ii), p. 44 (res(α′/α) = inf(α)); it also appears inside the proof of Goulden–Jackson, Theorem 1.2.2, p. 15.

Item 2.4 is Goulden–Jackson, Theorem 1.2.2 (Residue Composition), p. 15, and Sambale, Lemma 7.4(iii), p. 44, together with Gessel, Theorem 4.1.1, p. 238 (order 1) and Exercise 4.1.2, p. 239 (order m).

Item 2.5: the definition and the subring property are Stanley EC2, Definition 6.1.1, p. 174, and pp. 175 and 182, with Kauers–Paule, Theorem 6.3, p. 124, and Melczer, Proposition 2.12, p. 55. Rational Hadamard products are Stanley EC1, Proposition 4.2.5, p. 471, and Lando, Theorem 2.4, p. 24. Rational times algebraic is Stanley EC2, Proposition 6.1.11, p. 182 (characteristic 0), and Lando, Theorem 4.15, p. 57; for characteristic p see Stanley EC2, Exercise 6.11(a), p. 234. The diagonal is Stanley EC2, Theorem 6.3.3, p. 195, and Melczer, Proposition 3.7, p. 103.

Item 2.6 is Stanley EC2, Proposition 6.4.1, p. 203 (definition of D-finite), the definition of P-recursive and Proposition 6.4.3, p. 204, Theorem 6.4.6, p. 205 (algebraic implies D-finite, char K = 0), Theorem 6.4.9, p. 207 (subalgebra), and Theorem 6.4.12, p. 210 (Hadamard products). See also Flajolet–Sedgewick, Definition B.1, p. 748, Theorem B.2 and Note B.12, p. 749; Kauers–Paule, Theorem 6.1, p. 118, and Theorems 7.1 and 7.2, pp. 140–142; Melczer, Propositions 2.13, 2.14 and 2.15, pp. 58–61; and Lando, Theorem 4.17, p. 57 (Hadamard products).

The closure of D-finite series under algebraic substitution in item 2.6 is Stanley EC2, Theorem 6.4.10, p. 208, and Flajolet–Sedgewick, Theorem B.2, p. 749. Item 2.7 is Stanley EC2, Theorem 6.1.5, p. 177, Sambale, Theorem 7.10, p. 47, Melczer, Proposition 2.7, p. 41, and Kauers–Paule, Theorem 6.2, p. 122.

### 3. Lagrange inversion

Item 3.1 is Stanley EC2, Theorem 5.4.2, p. 39 ((5.55), for all k, n ∈ ℤ when G(0) ≠ 0), and Corollary 5.4.3, p. 43 ((5.65), H a power series or Laurent series). It is also Gessel, Theorem 2.1.1, (2.1.1), p. 214, with (2.2.1), p. 216, and Flajolet–Sedgewick, Theorem A.2, (12)–(14), p. 732. See also Goulden–Jackson, Theorem 1.2.4(1), p. 17; Aigner, Theorem 3.8, p. 117, and Corollary 3.9, p. 120; Comtet, §3.8, Theorem A, p. 148, and Theorem B, [8c′], p. 150; and Merlini–Sprugnoli–Verri, (2.1), p. 235, and rule K6, p. 236.

Item 3.2 is Gessel, Theorem 2.1.1, (2.1.4), p. 214, and Goulden–Jackson, Theorem 1.2.4(2), p. 17, together with Merlini–Sprugnoli–Verri, rule G6 ("diagonalization"), p. 236.

Item 3.3 is Stanley EC2, Theorem 5.4.2, (5.53), p. 39, with Corollary 5.4.3, (5.64), p. 43, written in residue form, and Gessel, (2.1.7) and (2.1.9), p. 215, with the residue proof on pp. 238–239. See also Sambale, Theorem 7.5, p. 45 (the case H(x) = x: [Xᵏ] of the reverse is res(α⁻ᵏ)/k), and the proof of Goulden–Jackson, Theorem 1.2.4, p. 17.

Item 3.4 is Goulden–Jackson, Theorem 1.2.9(1) (Multivariate Lagrange), p. 21, verbatim, which rests on the multivariate residue composition, Theorem 1.2.8, p. 19. Good, Theorem 9, p. 373, gives it in analytic form, with the determinant ‖δ − (z_μ/f_μ) ∂f_μ/∂z_ν‖; this has the same determinant (det(I − AB) = det(I − BA) with diagonal factors). Good, Theorem 10, p. 374, is the series form. Sambale, Theorem 9.8, p. 61 (Lagrange–Good), gives the expansion α = Σ c_k β^k, with c_k the coefficient of X^k in α ∏(Xᵢ/βᵢ)^{kᵢ+1} det J(β).

Item 3.5 is Graham–Knuth–Patashnik, §7.5, p. 360 (statement), with the geometric proof on p. 361. The generalised lemma (entries ≤ 1, sum l > 0, exactly l good cyclic shifts) is on p. 363 and is exercise 7.13, p. 373. It is also Stanley EC2, Lemma 5.3.7, p. 33, with the statement on p. 34 that precisely k conjugates lie in B* when φ(w) = −k, and Gessel, Lemma 4.5.2, p. 244, which applies it on pp. 243–244 to prove [xⁿ]fᵏ = (k/n)[tⁿ⁻ᵏ]R(t)ⁿ. Stanley EC2, Theorem 5.3.10, p. 36, is the forest count it serves.

### 4. Generating functions and the symbolic method

Item 4.1 is Graham–Knuth–Patashnik, Section 7.2: equation (7.18) ($zG'(z)$ generates $ng_n$) and the convolution (7.20), p. 334, with (7.21) (multiplication by $1/(1-z)$ gives partial sums), p. 335; the exponential rules are (7.73) (derivative = left shift), p. 365, and the binomial convolution (7.75), p. 366. The same rules appear in Wilf, Section 2.2, Rules 2, 3 and 5, pp. 36, 38 and 39, and Section 2.3, Rules 1′ and 3′, pp. 42 and 44. The EGF product is also Stanley EC2, Proposition 5.1.1, pp. 1–2, and Flajolet–Sedgewick, equation (2) of Section II.2, p. 100.

Item 4.2 is Stanley EC1, Theorem 4.1.1, pp. 464–465, stated over $\mathbb C$. The polynomial case is Stanley EC1, Corollary 4.3.1, p. 472, where $P(1)\ne0$ is equivalent to $\deg f=d$, and Kauers–Paule, Theorem 3.1, p. 47. The equivalence of the first two conditions over an arbitrary field is Kauers–Paule, Theorem 4.3, p. 74. The basis $n^iu_j^n$ for the solution space of the recurrence is Kauers–Paule, Theorem 4.1, p. 69.

Item 4.3 is Stanley EC1, Theorem 2.1.1, p. 195, and Aigner, Theorem 5.1, p. 184, for the subset form. The sequence form is Stanley EC1, equations (2.9)–(2.10), p. 198. Aigner, p. 64, derives binomial inversion from $\hat B(z)=\hat A(z)e^z$. Graham–Knuth–Patashnik, equation (5.48), p. 192, gives the equivalent symmetric-sign form. The derangement formula and its EGF $e^{-x}/(1-x)$ are Stanley EC1, Example 2.2.1 and equation (2.12), pp. 198–199. Wilf derives the same EGF on p. 47.

Item 4.4: invertibility of $\zeta$ is Stanley EC1, Proposition 3.6.2, p. 262, and the first paragraph of Section 3.7, p. 264. The inversion formula is Stanley EC1, Proposition 3.7.1, p. 264, under exactly the hypothesis that principal order ideals are finite; see also Aigner, Theorem 5.5, p. 194. The Boolean lattice is Stanley EC1, Example 3.8.3, p. 267. The divisor lattice is Example 3.8.4, pp. 267–268, where the classical $\mu(s/r)$ appears on p. 268. The partition lattice is Example 3.10.4, with $\mu_n=(-1)^{n-1}(n-1)!$ as equation (3.37), p. 279.

Item 4.5 is Stanley EC2, Corollary 5.1.6, p. 5, stated over a field of characteristic 0. The block-weighted form, with $f(n)$ replaced by $tf(n)$, is Stanley EC2, Example 5.2.2, p. 12. It is also Wilf, Theorem 3.11, equations (3.5)–(3.6), p. 86, for the hand enumerator $H(x,y)=e^{yD(x)}$.

Item 4.6 is Flajolet–Sedgewick, Theorem II.1, pp. 103–104, which assumes $\mathcal B_0=\varnothing$, together with the derivation of SET and CYC on p. 103. The labelled product is Stanley EC2, Proposition 5.1.1, pp. 1–2.

Item 4.7 is Flajolet–Sedgewick, Theorem I.1, p. 27, which includes the powerset, multiset, and cycle formulas with Euler's $\varphi$ and assumes $\mathcal B_0=\varnothing$. Wilf, Theorem 3.21, equation (3.32), p. 100, gives the multiset product in prefab form.

The compositional formula in item 4.5 is Stanley EC2, Theorem 5.1.4, p. 3.

### 5. Binomial coefficients and finite differences

Item 5.1: the binomial theorem is Graham–Knuth–Patashnik, (5.12), p. 162, and Aigner, (12), p. 14. Pascal's rule for a general upper argument and all integers $k$ is Graham–Knuth–Patashnik, (5.8), p. 158, and Aigner, (5), p. 12. Upper negation is Graham–Knuth–Patashnik, (5.14), p. 164, and Aigner, (7), p. 12. Symmetry is Graham–Knuth–Patashnik, (5.4), p. 156, for integers $n\ge0$ and $k$.

Item 5.2: Vandermonde's convolution is Graham–Knuth–Patashnik, (5.27), p. 170, and Aigner, (15), pp. 14–15. The falling- and rising-factorial binomial theorems are Aigner, (16)–(17), p. 15, and Comtet, [13c] and [13d], p. 44. Comtet writes $(x)_n$ for the falling factorial and $\langle x\rangle_n$ for the rising factorial.

Item 5.3: upper summation is Graham–Knuth–Patashnik, (5.10), p. 160, and Aigner, (8), p. 13. Parallel summation is Graham–Knuth–Patashnik, (5.9), p. 159, for real $r$, and Aigner, (9), p. 13. The sum of squares is Aigner, Example, p. 15. The alternating partial sum is Graham–Knuth–Patashnik, (5.16), p. 165, for real $r$, and Aigner, (10), p. 13. The full alternating sum is Aigner, (14), p. 14.

Item 5.4: the definition of $\Delta$ is Graham–Knuth–Patashnik, (2.42), p. 47, and $\Delta x^{\underline m}=mx^{\underline{m-1}}$ is (2.45), p. 48. The formula $\Delta^nf(x)=\sum_k(-1)^{n-k}\binom nkf(x+k)$ is Graham–Knuth–Patashnik, (5.40), p. 188, and Stanley EC1, (1.97), p. 77. The identity $\Delta\binom xk=\binom x{k-1}$, vanishing beyond the degree, and the Newton series are Graham–Knuth–Patashnik, pp. 189–190. Stanley EC1, Proposition 1.9.2(a)–(c), p. 79, gives $\Delta^{d+1}f=0$, Newton's expansion, and $\Delta^k0^d=k!S(d,k)$; the case $k=d$ gives $\Delta^dx^d=d!$.

Item 5.5: definite summation is Graham–Knuth–Patashnik, (2.47)–(2.48), p. 49. The falling-power sum is (2.50), p. 50, for integers $m,n\ge0$. Summation by parts is (2.56), p. 55, in indefinite form, with the definite version stated in the following text.

Item 5.6 is Stanley EC1, Corollary 1.9.3, p. 79. It is stated through $\Delta^kf(0)\in\mathbb Z$, which equals the Newton coefficient by Proposition 1.9.2(b).

### 6. Hypergeometric summation

For the definition of ${}_pF_q$, see DLMF 16.2.1, p. 404, which assumes that no $b_j$ is a nonpositive integer. See also Graham–Knuth–Patashnik, (5.76), p. 205, and Kauers–Paule, p. 96. Kauers–Paule, p. 99, also defines hypergeometric sequences and the telescoping problem.

Item 6.1 is DLMF 15.4.24, p. 387; Graham–Knuth–Patashnik, (5.93), p. 212; and Kauers–Paule, p. 97, under "Vandermonde". Gauss's nonterminating form is DLMF 15.4.20, p. 387, and Graham–Knuth–Patashnik, (5.92), p. 212.

Item 6.2 is DLMF 16.4.3, p. 406; Graham–Knuth–Patashnik, (5.97), p. 214; Petkovšek–Wilf–Zeilberger, identity (III), p. 43; and Kauers–Paule, p. 97.

Item 6.3 is Petkovšek–Wilf–Zeilberger, Section 5.1, pp. 75–76, for the problem and the decision property. The fact that $z_n=y(n)t_n$ with rational $y$ is equation (5.2.1) on p. 77, and the field has characteristic 0 by the convention on p. 77. Kauers–Paule, Section 5.4, pp. 99–101, proves that every hypergeometric solution is a rational multiple of $a_n$ and derives the Gosper equation.

Item 6.4 is Petkovšek–Wilf–Zeilberger, Theorem 6.2.1, p. 107, with the telescoped recurrence (6.1.3) on p. 104 and the proper-hypergeometric definition on p. 64. Kauers–Paule, Theorem 5.1, p. 107, gives the same result with the proviso "for all $n,k$ where $w(n,k)$ and $w(n,k+1)$ are defined".

Item 6.5 is Petkovšek–Wilf–Zeilberger, Section 7.1. The WZ equation (7.1.2) and the term "WZ pair" are on p. 124. The certificate $R=G/F$ and the hypothesis (G1) are on p. 126. Theorem 7.1.1 is on p. 127. Rationality of $G/F$ when $G$ comes from Gosper's algorithm is noted on p. 125.

### 7. Stirling numbers

Item 7.1 is Graham–Knuth–Patashnik, equations (6.3) and (6.8), pp. 259 and 261, repeated in Table 264, p. 264. See also Stanley EC1, equation (1.93), p. 74 (second kind), and Lemma 1.3.6, p. 26 (first kind), and Charalambides 2002, Theorem 8.7 and Corollary 8.3, equations (8.26)–(8.28), pp. 293–294. DLMF 26.8.18 and 26.8.22, p. 625, give the same recurrences with the signed $s(n,k)$.

Item 7.2 is Graham–Knuth–Patashnik, equations (6.10)–(6.13), pp. 262–263 (summarised under "Converting between powers" in Table 264, p. 264). See also Stanley EC1, equation (1.28) (Proposition 1.3.7), p. 27, together with equation (1.94d), p. 74, and the signed form $\sum_k s(n,k)x^k=(x)_n$ on p. 76. Further sources are Comtet, Theorem 5.2B, [2c], p. 207, and Theorem 5.5A, [5e]–[5f], p. 213, and Charalambides 2002, Definition 8.1 with (8.2)–(8.5), p. 278. DLMF 26.8.7 (p. 624) and 26.8.10 (p. 625) give the falling-factorial pair.

Item 7.3 is Stanley EC1, Proposition 1.9.1(a), p. 76, and Graham–Knuth–Patashnik, equation (6.31), p. 266, with both inversion formulas in Table 264, p. 264. See also Charalambides 2002, Theorem 8.2, equation (8.13), p. 281, Comtet, [5c], p. 213, which states the matrix inverse, and DLMF 26.8.39, p. 625.

Item 7.4 is Stanley EC1, equation (1.94a), p. 74, with the surjection count (entry 3 of the Twelvefold Way) on p. 75. See also Comtet, Theorem 5.1A, [1b]–[1d], pp. 204–205, Charalambides 2002, Theorem 8.4, equation (8.19), p. 289, and DLMF 26.8.6, p. 624.

Item 7.5: the exponential generating function of the second kind is Stanley EC1, equation (1.94b), p. 74, and Comtet, Theorem 5.2A, [2a], p. 206. The ordinary generating function is Stanley EC1, equation (1.94c), p. 74, and Comtet, Theorem 5.2C, [2d], p. 207. For the first kind see Charalambides 2002, Corollary 8.1, equation (8.18), p. 283, which gives the unsigned form; Theorem 8.3, equations (8.16)–(8.17), p. 282, gives the signed first-kind and the second-kind exponential generating functions. Graham–Knuth–Patashnik, Table 352, p. 352, has all of them: (7.47) for the ordinary generating function, (7.49) and (7.50) for the exponential ones, and (7.54) and (7.55) for the two bivariate forms exactly as stated. Comtet, [2b], p. 206, also gives the second-kind bivariate form. DLMF 26.8.11–26.8.13, p. 625, give the second kind. DLMF 26.8.8 (p. 624) and 26.8.9 (p. 625) give the signed first kind.

Item 7.6 is Graham–Knuth–Patashnik, Table 264 ("Special values"), p. 264. See also Stanley EC1, p. 74, for $S(n,2)$ and $S(n,n-1)$, Aigner, §1.4, equation (4), p. 27, for $s_{n,2}=(n-1)!H_{n-1}$, and DLMF 26.8.14–26.8.17, p. 625, in signed form.

Item 7.7 is Aigner, Exercise 3.43, p. 111. Its hint expresses $P_m(n)=\sum_{k<n}k^m$ through $S_{m,j}$ and $\sum_{k<n}k^{\underline j}=n^{\underline{j+1}}/(j+1)$, and the solution on p. 525 writes out $P_m(n)=\sum_jS_{m,j}\,n^{\underline{j+1}}/(j+1)$. This exact identity was not found stated as a numbered formula in Graham–Knuth–Patashnik, Stanley EC1 or Comtet.

Item 7.8 is Graham–Knuth–Patashnik, equations (6.32) and (6.33), pp. 266–267. The boundary conventions in (6.32) match those of 7.8.

Item 7.9 is Graham–Knuth–Patashnik, equations (6.37) (Worpitzky) and (6.39), p. 269. Graham–Knuth–Patashnik count ascents rather than descents (p. 267), which gives the same numbers. The generating function is Stanley EC1, Proposition 1.4.4, equation (1.37), p. 33, with $A_d(x)=\sum_{w\in S_d}x^{1+\mathrm{des}(w)}$, equation (1.36), p. 32. See also Comtet, §6.5, Theorems 6.5B–6.5D, pp. 242–243 (Worpitzky).

Item 7.10 is Graham–Knuth–Patashnik, equations (6.15) and (6.16), p. 265. See also Charalambides 2002, Theorem 8.9(a), equation (8.31), p. 297, Comtet, Theorem 5.3B, [3c], p. 209, which gives the shifted form, and DLMF 26.8.25, p. 625.

Item 7.11 is Stanley EC1, Proposition 1.9.1(b), p. 76, and Riordan, equation (40), p. 34, for the inversion, and Comtet, Theorem 5.2D, [2e], p. 207, Charalambides 2002, Theorems 8.1 and 8.11, pp. 280 and 298, and DLMF 26.8.3 and 26.8.5, p. 624, for the symmetric-function forms.

### 8. Bell numbers and Bell polynomials

Item 8.1 is Comtet, §5.4, Theorem 5.4A, [4a]–[4d], p. 210, which gives the definition, the exponential generating function, the recurrence and Dobiński's formula. See also Stanley EC1, equations (1.94e) and (1.94f), p. 74, and DLMF 26.7.2 and 26.7.4–26.7.6, p. 623. For Dobiński's formula see also Pitman, equation (1.29), p. 21, and Mansour–Schork, Theorem 3.20, equation (3.19), p. 60.

Item 8.2 is Mansour–Schork, Theorem 3.29(3), (5) and (6), p. 63, which also gives the Dobiński form in (4). See also Roman, §4.1.3 ("The exponential polynomials"), p. 64, which gives the generating function, the binomial identity and the recurrence (4.1.5), with Dobiński's formula on p. 66, and Pitman, Exercise 1.2.5, equation (1.17), p. 19, for binomial type in general.

Item 8.3 is Comtet, §3.3, [3a′], p. 133, and Theorem 3.3A, [3d]–[3e], p. 134, with the scaling identity $B_{n,k}(abx_1,ab^2x_2,\ldots)=a^kb^nB_{n,k}$ stated at the end of the proof on p. 135. The set-partition form is Pitman, equation (1.7), p. 16, with the exponential generating function in equation (1.9), p. 17. See also Charalambides 2002, Definition 11.2, equation (11.2), with scaling in (11.4), p. 412, and Theorem 11.1(b), equation (11.7), p. 413. Charalambides writes the scaling as $B_{n,k}(abx_1,a^2bx_2,\ldots)=a^nb^kB_{n,k}$, the same identity with $a$ and $b$ exchanged.

Item 8.4 is Comtet, Theorem 3.3B, [3g], [3h], [3i] and [3i′], p. 135, which gives the Stirling, Lah, cycle and idempotent cases. For the rooted forests, Pitman, Example 1.6, p. 29, gives $B_{n,k}(\bullet^{\bullet-1})=\binom nk k\,n^{n-k-1}=\binom{n-1}{k-1}n^{n-k}$. Comtet, §1.18, Theorem E, p. 70, gives $\binom{n-1}{k-1}n^{n-k}$ as the number of rooted forests on $[n]$ with $k$ roots. See also Pitman, Exercises 1.2.2 and 1.2.3, equations (1.13) and (1.15), p. 18.

Item 8.5: the Faà di Bruno formula is Comtet, §3.4, Theorem 3.4A, [4c], p. 137 (with Theorem 3.4C, [4i], p. 139, for derivatives), and Charalambides 2002, Theorem 11.4, p. 420. The matrix form is Comtet, §3.7, Theorem 3.7A, [7e], p. 145, $B(f\circ g)=B(g)\,B(f)$ ("Jabotinsky matrices", here with $\Omega_n=1/n!$). The same statement is Pitman, Exercise 1.2.4, p. 19.

Item 8.6 is Comtet, [3b]–[3c], p. 134, for the definition and generating function of $Y_n$. For the recurrence see Charalambides 2002, Theorem 11.2(a), equation (11.10), p. 415. For moments and cumulants see Comtet, Chapter III Exercise 11(2), p. 160, Pitman, Exercise 1.3.1, equation (1.30), p. 21 (also (1.26), p. 20), and Charalambides 2002, Example 11.4, p. 426.

Item 8.7 is Comtet, Chapter V Supplement, Exercise 11, p. 225. That exercise states $\varpi(p^v+h)\equiv v\varpi(h)+\varpi(h+1)\pmod p$, which with $v=1$ is 8.7. No other local reference was found to state it.

The inverse cumulant formula in item 8.6 is Pitman, equation (1.30), p. 21.

### 9. Lah numbers, rising and falling factorials

Item 9.1 is Charalambides 2002, equation (8.44), p. 303, with the recurrence as Theorem 8.19, equation (8.54), p. 309, at $s=-1$. Charalambides' signed $L(n,k)=(-1)^n|L(n,k)|$ gives $|L(n+1,k)|=(n+k)|L(n,k)|+|L(n,k-1)|$. See also Comtet, Theorem 3.3B, [3h], p. 135, and Chapter III Exercise 2, p. 156, where Comtet's $L_{n,k}$ is signed. Graham–Knuth–Patashnik give the closed form and the recurrence in Exercise 6.31, p. 312, answer p. 552. Mansour–Schork, equation (2.11), p. 41, gives the closed form and Aigner, Exercises 2.40, 2.41 and 2.46, pp. 76–77, give the formula, the recurrence and the combinatorial meaning.

Item 9.2: the first expansion is Charalambides 2002, equation (8.41), p. 302 (with (8.40) for the signed version), Graham–Knuth–Patashnik, Exercise 6.31, p. 312, and Aigner, Exercise 2.40, p. 76. The inverse relation and the involution are Comtet, Chapter III Exercise 2(2)–(3), p. 156, Riordan, Chapter 2 Problem 16, pp. 43–44, and Charalambides 2002, Theorem 8.18, equation (8.53), p. 308, at $s=-1$. The factorisation through Stirling numbers is Charalambides 2002, Remark 8.6, pp. 304–305, which states $\sum_r|s(n,r)|S(r,k)=\frac{n!}{k!}\binom{n-1}{k-1}$. Comtet, Exercise III.2(4), p. 156, gives it in signed form.

Item 9.3 is Comtet, [3j], p. 135. The same result is Charalambides 2002, Theorem 8.14, equation (8.47), p. 305, at $s=-1$ (signed), and Riordan, Chapter 2 Problem 16(b), p. 44.

Item 9.4 is Pitman, Exercise 1.2.7, equations (1.19)–(1.21), pp. 19–20. It defines $(x)_{n\downarrow\alpha}=\sum_kS^{\alpha,\beta}_{n,k}(x)_{k\downarrow\beta}$ with exponential generating function $\frac1{k!}w^{\alpha,\beta}(\xi)^k$, $w^{\alpha,\beta}(\xi)=\beta^{-1}((1+\alpha\xi)^{\beta/\alpha}-1)$, and gives the limiting cases $\alpha=0$ and $\beta=0$ explicitly. This matches 9.4 with $(\alpha,\beta)=(h,g)$. The same coefficients appear as generalized factorial coefficients in Charalambides 2002, §8.4: definition (8.39) and Definition 8.2, p. 302, the change to increments in Remark 8.5(a), p. 303, the exponential generating function in Theorem 8.14, equation (8.47), p. 305, and the Stirling limits in Theorem 8.17, equation (8.51), p. 307. They also appear in Charalambides 2005, Definition 2.3, p. 97, and Theorem 2.13, equation (2.59), p. 100 (the noncentral version; $r=0$ gives the central one).

### 10. Integer partitions

Item 10.1 is Stanley EC1, equations (1.76) and (1.77), pp. 61–62, with the general product for restricted multiplicities in Proposition 1.8.1 and Corollary 1.8.2, p. 62; conjugation (at most k parts versus largest part at most k) is the remark preceding (1.76), p. 61. See also Charalambides, Corollary 10.2, equation (10.15), p. 375, and Theorem 10.5, p. 384 (at most k parts equals no part exceeding k, generating function ∏_{i≤k}(1−t^i)^{-1}); DLMF 27.14.3, p. 646 (p(n)), and DLMF 26.10.5, p. 628 (parts from a set S). The distinct-parts product (1+q)(1+q^2)··· is in Stanley EC1, p. 64 (first proof of Proposition 1.8.5), and Pak, §2.3.4, p. 14.

Item 10.2 is Stanley EC1, Proposition 1.8.5, p. 63 (proofs pp. 64–65), Charalambides, Theorem 10.4, equation (10.22), p. 383, and DLMF 26.10.12, p. 628. The Glaisher generalisation is Pak, §3.2.3 (Glaisher's Theorem), p. 23, and Aigner, Exercise 3.66, p. 133 (Glaisher's bijection for d = 2 is Exercise 3.65, p. 133); Euler's theorem itself is Pak, §3.1, p. 22.

Item 10.3 is Stanley EC1, Proposition 1.8.7, equations (1.88)–(1.89), p. 69, with the recurrence (1.91), p. 70; DLMF 27.14.4–27.14.6, p. 646; Aigner, Theorem 3.10, equation (15), p. 129, with the recurrence on p. 130; Charalambides, Theorem 10.9 (the combinatorial form E(n) = Q_0(n) − Q_1(n)), p. 389, Corollary 10.5, equation (10.36), p. 393, and Corollary 10.6, equation (10.37), p. 394; Comtet, §2.5, Theorem B, [5g]–[5h], p. 104; and Pak, §5.1.1, p. 33, where the sign $(-1)^{m-1}$ is a misprint for $(-1)^m$.

Item 10.4, in exactly the stated form ∏(1−q^{2n})(1+zq^{2n−1})(1+z^{-1}q^{2n−1}) = Σ z^n q^{n^2}, is Goulden–Jackson, 2.5.24 (The Jacobi Triple Product Identity), pp. 91–92; Charalambides, Theorem 10.11 (Gauss–Jacobi identity), equation (10.38), p. 394; Pak, §6.1.1, p. 38; and Comtet, §2.5, Theorem D, [5n], p. 106 (product indexed from i = 0). Aigner, Theorem 3.11, equation (16), p. 130, gives the equivalent form ∏(1+zq^k)(1+z^{-1}q^{k-1})(1−q^k) = Σ q^{n(n+1)/2}z^n, and DLMF 17.8.1, p. 427, gives Σ(−z)^n q^{n(n−1)/2} = (q, z, q/z; q)_∞.

Item 10.5: the quotient formula is Aigner, §1.6, equation (4), p. 38 (with (3), p. 37), and DLMF 26.9.4, p. 627. Polynomiality with nonnegative integer coefficients is Stanley EC1, p. 55 (from (1.66)–(1.67)). The rectangle interpretation is Stanley EC1, Proposition 1.7.3, p. 59, Aigner, §1.6, Proposition 1.1, equation (6), p. 38, DLMF 26.9.6, p. 627, and Pak, §2.2.5, p. 13. The recurrence exactly as stated, [n k] = [n−1 k−1] + q^k[n−1 k], is Aigner, §1.6, equation (1), p. 36; Stanley EC1, (1.67), p. 55, and Goulden–Jackson, 2.6.7, p. 100, give the companion recurrence [n k] = [n−1 k] + q^{n−k}[n−1 k−1]. The finite product expansion ∏_{i=0}^{n−1}(1+q^i t) = Σ q^{k(k−1)/2}[n k] t^k is Stanley EC1, equation (1.87), p. 68 (called there the q-binomial theorem); see also DLMF 17.2.35, p. 421 (with −z in place of t), Goulden–Jackson, 2.6.12(1), p. 104, and Aigner, §1.6, Corollary 1.2, p. 39 (the variant ∏_{i=1}^n(1+xq^i) with q^{k(k+1)/2}).

Item 10.6: the q-binomial theorem is DLMF 17.2.37, p. 421 (and 17.5.2, p. 423), and Goulden–Jackson, 2.6.14(3), p. 105; the second identity is DLMF 17.5.4 (Euler's first sum), p. 423, Goulden–Jackson, 2.6.14(2), p. 105, and Stanley EC1, the q-exponential identity on p. 67 (Proposition 1.8.6(a), equation (1.82), p. 65, is the same with x replaced by xq); the third identity is DLMF 17.5.1 (Euler's second sum, with z replaced by −z), p. 423, Goulden–Jackson, 2.6.14(1), p. 105, Comtet, §2.5, [5o], p. 106 (with [5p] for the reciprocal), and, with the index shifted, Stanley EC1, Proposition 1.8.6(c), equation (1.83), p. 66, and Charalambides, Theorem 10.10, equations (10.34)–(10.35), p. 392. The DLMF statements are analytic (|q| < 1, |z| < 1); the formal reading is that of Goulden–Jackson and Stanley.

Item 10.7, both identities in the stated form, is DLMF 17.2.49–17.2.50, p. 422, Aigner, Highlight "The Rogers–Ramanujan Identities", equations (1) and (1′), p. 506, together with the combinatorial reading in the text that follows on p. 506, and Pak, §7.1.1, p. 43 (with the combinatorial interpretation for the first identity). The combinatorial forms are DLMF 26.10.13–26.10.14, p. 628 (p(D2, n) = p(∈A_{1,5}, n) and p(D2, ∈T, n) = p(∈A_{2,5}, n)). Flajolet–Sedgewick, equation (76), p. 331, also displays both identities; Comtet, p. 107, displays the first.

Item 10.8 is DLMF 27.14.7, p. 646 (which prints $\sigma_1(n)$ for $\sigma_1(k)$), where it is derived by logarithmic differentiation of the generating function, and Aigner, Exercise 3.77, p. 134. DLMF 26.9.9, p. 627, gives the analogue for at most k parts, and 26.10.11, p. 628, for parts in a set S.

Item 10.10 is Stanley EC1, §1.2, p. 18 (bijection of k-compositions of n with (k−1)-subsets of [n−1]), DLMF 26.11.3, p. 628 (k parts only), and Aigner, Exercise 3.64, p. 132 (k parts only).

Item 10.9 is Stanley EC1, Proposition 1.8.4, p. 63, and Charalambides 2002, Theorem 10.8, p. 387, for self-conjugate partitions, and Stanley EC1, Proposition 1.8.6(b), p. 65, and Pak, §2.3.1, p. 13, for the Durfee-square identity.

### 11. Finite operator calculus, Appell and Sheffer sequences

Item 11.1 is Rota–Kahaner–Odlyzko, Section 2, p. 687 (definition of shift-invariant operator, with the shifts $E^a$), First Expansion Theorem (Theorem 2), p. 691, and the isomorphism theorem (Theorem 3), p. 692; the series $f(t)=\sum_k[Tx^k]_{x=0}t^k/k!$ is their *indicator* of $T$, Section 4, p. 694. Roman gives the same in his own notation: operators $f(t)$ acting by (2.2.2), p. 12, product equals composition (2.2.3), p. 13, translation $e^{yt}$ and forward difference $e^{yt}-1$, p. 14, and Theorem 2.2.7 with Corollaries 2.2.8–2.2.9, pp. 15–17 (an operator has the form $g(t)$ iff it commutes with $D$, iff with every delta operator, iff with every translation). Kung–Rota–Yan, Boole's formula 4.3.1 ($E^a=e^{aD}$), p. 189, and the isomorphism theorem 4.3.5, p. 194.

Item 11.2 is Rota–Kahaner–Odlyzko, p. 687 (delta operator), Propositions 1–3, pp. 687–689 (basic sequence: $p_0=1$, $p_n(0)=0$, $Qp_n=np_{n-1}$; existence and uniqueness), and Theorem 3, Corollary 2, p. 693 ($Q$ is delta iff its series has $f(0)=0$, $f'(0)\ne0$). The examples are in their Section 13: backward difference $I-E^{-1}$ with basic polynomials $x(x+1)\cdots(x+n-1)$, p. 742; Abel polynomials as basic polynomials of $E^aD$, p. 744; exponential (Touchard) polynomials as basic polynomials of $\log(I+D)$, p. 747. Roman covers the same pairs: Theorem 2.4.5, p. 25 (characterisation of associated sequences), Examples 2–3, p. 29 (lower factorials for $e^t-1$, Abel polynomials for $te^{at}$), §4.1.3, pp. 63–64 (exponential polynomials), and p. 100 ($x^{(n)}$ associated to $1-e^{-t}$). Kung–Rota–Yan, Lemma 4.3.2 and definition of basic sequence, p. 190, Abel polynomials p. 197, exponential polynomials p. 214.

Item 11.3 is Rota–Kahaner–Odlyzko, Theorem 1, pp. 689–691 (binomial type iff basic sequence of a delta operator), with the generating function in Theorem 3, Corollary 3, p. 693. Roman, Theorem 2.4.7 (binomial identity), p. 26, and Theorem 2.4.3, p. 25 (generating function); Kung–Rota–Yan, Theorem 4.3.3 (BT1–BT4), pp. 190–191, which states the generating function exactly as $\sum p_n(x)t^n/n!=\exp(xf(t))$ with $f$ the compositional inverse of the indicator of $Q$.

Item 11.4 is Rota–Kahaner–Odlyzko, Theorem 2 (First Expansion Theorem), p. 691; Kung–Rota–Yan, 4.3.4, p. 193; Roman, Theorem 2.4.1, p. 25 (series form).

Item 11.5 is Rota–Kahaner–Odlyzko, Proposition 4 ($Q=DP$) and Theorem 4 (Closed forms), formula (3), p. 695; Roman, Theorem 3.8.1(ii), p. 50, in the form $p_n(x)=x\,(f(t)/t)^{-n}x^{n-1}$; Kung–Rota–Yan, Lemma 4.3.8, p. 195, and Proposition 4.3.10(c), p. 196.

Item 11.6 is Rota–Kahaner–Odlyzko, Section 5: definition of Sheffer set, p. 698, Proposition 1 ($s_n=S^{-1}q_n$), pp. 698–699, Proposition 2 (Binomial Theorem $s_n(x+y)=\sum\binom nks_k(x)q_{n-k}(y)$), pp. 700–701, Proposition 5 (generating function $s(q^{-1}(t))^{-1}e^{xq^{-1}(t)}$), p. 702, and Proposition 6 (the binomial identity characterises Sheffer sets), p. 703. Roman, Theorem 2.3.4 (generating function $g(\bar f(t))^{-1}e^{y\bar f(t)}$), p. 18, Theorem 2.3.6, p. 20, Theorem 2.3.7 ($f(t)s_n=ns_{n-1}$), p. 20, and Theorem 2.3.9 (Sheffer identity), p. 21. Kung–Rota–Yan, Theorem 4.4.1 (SS1–SS4), p. 205, is the closest match to the statement as written. Boas–Buck, §10, (10.1), p. 33, give the same class without the factor $n!$ (Sheffer's "type zero").

Item 11.7 is Roman, Section 2.5, pp. 26–27: Theorem 2.5.3 (generating function $e^{yt}/g(t)$), Theorem 2.5.4 (conjugate representation), Theorem 2.5.6 ($s_n'=ns_{n-1}$), with the remark on the $n!$ normalisation on p. 27; Kung–Rota–Yan, p. 209 ($s_n(x)=\sum_k\binom nka_{n-k}x^k$). Rota–Kahaner–Odlyzko define Appell sets as Sheffer sets for $D$, p. 709, and Theorem 7, Corollary 2, p. 709, gives the commutative group law under umbral composition; the explicit group statement is Roman, Theorem 3.5.5, p. 44, specialised to pairs $(g(t),t)$, and Shapiro et al., Theorem 6.14, p. 142, together with p. 58 (Appell subgroup $\cong$ multiplicative group $F_0$). The three examples: Roman, Example 4, p. 30, and §4.2.1, p. 87 (Hermite, Appell for $g=e^{t^2/2}$, i.e. $A=e^{-t^2/2}$); Example 5, p. 30, and §4.2.2, p. 93 (Bernoulli, $g=(e^t-1)/t$); §4.2.3, p. 100 (Euler, $g=((e^t+1)/2)^a$, $a=1$). Costabile–Gualtieri–Napoli, §5.1, pp. 12–13, (39) and (42), and Boas–Buck, §9, (9.1), p. 28, give the $1/n!$-normalised Appell form.

Item 11.8 is Roman, Chapter 5, §1, pp. 131–132 (connection constants for Sheffer sequences, $c_{n,k}=\frac1{k!}\langle\frac{h(\bar f(t))}{g(\bar f(t))}l(\bar f(t))^k\mid x^n\rangle$, which reduces to the stated formula when $g=h=1$), with Example 1, p. 133 (rising versus falling factorials). Rota–Kahaner–Odlyzko, Theorem 7, Corollary 4, p. 710 (connection constants as a Sheffer set), with the Stirling cases on pp. 747–749 and the rising/falling (Laguerre, hence Lah) remark on p. 742. Kung–Rota–Yan, Corollary 4.5.3, pp. 213–214 (row polynomials of the connection matrix are basic for $q(p^{-1}(D))$), with the Stirling example p. 214. Shapiro et al., Theorem 6.17, p. 144, give the Riordan-array form.

Item 11.9 is Comtet, Theorem B, [1b], p. 128 (exactly the displayed identity, with the convention $u_0=1$ for the $k=0$ term in [1c]), and Theorem C, p. 130. Rota–Kahaner–Odlyzko state the same identity ("Abel's identity") on p. 745 as an instance of the First Expansion Theorem. The binomial-type statement for $x(x-an)^{n-1}$ is Roman, Example 3, pp. 29–30, and §4.1.5, pp. 72–73, and Kung–Rota–Yan, p. 197; Roman, (4.1.9), p. 73, gives the displayed identity in the form $(x+y-na)^n=\sum_k\binom nk x(x-ak)^{k-1}(y-a(n-k))^{n-k}$ (divided by $x$) and identifies it as the Sheffer identity for $(x-an)^n$. Graham–Knuth–Patashnik, (5.64), p. 202, is the general form; the displayed identity is (5.64) with $t=-z$, $r=x$, $s=y+nz$.

Item 11.10 is Rota–Taylor, Section 2, p. 695 (umbrae and the evaluation functional), Proposition 3.4, p. 699 (Appell sequences as $(x+\alpha)^k$), Section 4, eq. (1), p. 699, and p. 700 (the recurrence $(\beta+1)^n\simeq\beta^n$ for $n>1$, $\beta^0\simeq1$, and $e^{\beta x}\simeq x/(e^x-1)$), and Definition 6.1, p. 703 (with order $n=1$: $B_k(x)\simeq(\beta+x)^k$). Gessel, Section 2, pp. 398–400 (formal description with $\mathrm{eval}$), and Section 7, (7.2), p. 414 ($(B+1)^n=B^n+\delta_{n-1}$).

The second transfer formula and the recurrence in item 11.5 are Rota–Kahaner–Odlyzko, Theorem 4, p. 695, Roman, Theorem 3.8.1(i) and Corollary 3.7.2, p. 50, and Kung–Rota–Yan, Proposition 4.3.10, p. 196. Item 11.11 is Roman, Theorem 3.5.5, p. 44, and Rota–Kahaner–Odlyzko, Theorem 7, p. 708.

### 12. Riordan arrays

Item 12.1 is Shapiro et al., Definition 3.1, p. 47 (Riordan array $(g,f)$, $d_{n,k}=[t^n]g(t)f(t)^k$; proper when $g(0)\ne0$, $f(0)=0$, $f'(0)\ne0$), Theorem 3.1 (Fundamental Theorem of Riordan Arrays), p. 50, and (3.1.5), the "fundamental rule" $\sum_kd_{n,k}f_k=[t^n]d(t)f(h(t))$, p. 57.

Item 12.2 is Shapiro et al., (3.1.2), p. 51 (product law), Theorem 3.2, p. 52 (group, identity $(1,t)$, inverse $(1/g(\bar f),\bar f)$), Theorem 3.8, p. 60 (inverse via the Appell–Lagrange factorisation of Theorem 3.7, p. 59), and Section 3.2, pp. 58–59: Appell subgroup isomorphic to $F_0$ under multiplication (p. 58), Lagrange (associated) subgroup isomorphic to $(F_1,\circ)$ (p. 59). Costabile–Gualtieri–Napoli, (30) and Theorem 15, p. 10, state the same law for exponential arrays.

Item 12.3 is Shapiro et al., Section 4.1: Theorem 4.1 (Rogers; p.R.a. iff an $A$-sequence with $a_0\ne0$ exists), p. 70, (4.1.2) $h=tA(h)$, p. 71, Theorem 4.3 ($A(t)=t/\bar h(t)$), p. 72, Theorem 4.4 (existence and uniqueness of the $Z$-sequence for any lower triangular array with nonzero diagonal), p. 74, and Theorem 4.5 ($d=d_{0,0}/(1-tZ(h))$), p. 75.

Item 12.4 is Shapiro et al., Example 3.2, p. 49 (Pascal), Example 3.7, pp. 54–55 (inverse $(1/(1+t),t/(1+t))$, entries $(-1)^{n-k}\binom nk$), and p. 228, Fig. 7.4 (the Catalan triangle $(C,zC)$ with $c_{n,k}=\frac{k+1}{n+1}\binom{2n-k}n$); the Catalan matrix $(C(t),tC(t))$ also appears as a Bell matrix on p. 60 and via its $A$-sequence $1/(1-t)$ in Example 4.10, p. 90. (Shapiro's Example 3.3, p. 49, "a Catalan type triangle", is the different array $(1/\sqrt{1-4t},(1-\sqrt{1-4t})/2)$ with entries $\binom{2n-k}{n-k}$.)

Item 12.5 is Shapiro et al., Section 6.1: definition (6.1.1), p. 124 (with $g_0\ne0$, $f_1\ne0$), fundamental theorem (6.1.2) and the group law $[g,f][h,l]=[g\,h(f),l(f)]$, p. 125, Example 6.1, p. 125 (Pascal $[e^t,t]$); Section 6.4, pp. 153–154 (Stirling matrices $[1,\ln(1+t)]$, signed first kind, and $[1,e^t-1]$, second kind, with row polynomials $(x)_n$ and the exponential polynomials) and p. 170 (Lah numbers, in the signed form $[1,t/(t-1)]$ with entries $(-1)^kL(n,k)$). The Sheffer correspondence is Theorem 6.12, p. 140 (row polynomials of $(g,f)$ form the Sheffer sequence for Roman's pair $(1/g(\bar f),\bar f)$, i.e. generating function $g(t)e^{xf(t)}$), and Theorem 6.13, p. 141 (isomorphism of the Riordan and Sheffer groups), proved for a general sequence $(c_n)$ and specialised with $c_n=n!$. Costabile–Gualtieri–Napoli, Section 4, pp. 10–11 (exponential Riordan matrices, Theorems 15–16, and the isomorphism with He's Sheffer group, normalised without $n!$). The unsigned first-kind array $[1,\log(1-t)^{-1}]$ and the unsigned Lah array $[1,t/(1-t)]$ are not printed in that form in the local sources; their entries differ from those of the cited signed arrays by the factors $(-1)^{n-k}$ and $(-1)^k$ respectively (equivalently, they follow directly from the exponential generating functions of sections 7 and 9).

Item 12.6 is Shapiro et al., Theorem 3.3 and Corollary 3.1, pp. 53–54.

### 13. Bernoulli numbers and polynomials

Item 13.1 is DLMF 24.2.1–24.2.4, p. 588, with the values in Table 24.2.1, p. 589, and the
vanishing of odd-index numbers in DLMF 24.2.2. The recurrence is DLMF 24.5.3, p. 591
(stated as $\sum_{k=0}^{n-1}\binom nkB_k=0$ for $n\ge2$, the same identity with $n$ shifted by
one), and Graham–Knuth–Patashnik (6.79), p. 284, in the form
$\sum_{j=0}^m\binom{m+1}jB_j=[m=0]$. See also Graham–Knuth–Patashnik (6.81) and (6.84), p. 285,
Comtet §1.14, [14a] and [14d], p. 48, and Gessel 2003, (7.1)–(7.2) and Theorem 7.1, p. 414.
Arakawa–Ibukiyama–Kaneko, Definition 1.1, p. 3, and Theorem 1.12, p. 20, use the other
convention, $te^t/(e^t-1)$, so that their $B_1=+\frac12$.

Item 13.2 is DLMF 24.2.5, p. 588 (explicit Appell form), 24.4.34, p. 590 (derivative), and
24.4.12, p. 590 (translation). The integral $\int_x^{x+1}B_n(t)\,dt=x^n$ is DLMF 24.13.2, p. 594;
setting $x=0$ gives $\int_0^1B_n=0$. Arakawa–Ibukiyama–Kaneko take
$\int_x^{x+1}B_n=x^n$ as their definition (Definition 4.7, p. 55) and derive the rest in
Proposition 4.9 (3), (5), (6), p. 56. Comtet §1.14, [14e] and [14g], p. 48, and Roman §4.2, “The
Bernoulli Polynomials”, pp. 93–94 (the Appell identity), give the same facts.

Item 13.3 is DLMF 24.4.1 and 24.4.3, p. 589, together with 24.4.25 and 24.4.27, p. 590. It is
also Arakawa–Ibukiyama–Kaneko, Proposition 4.9 (1), (2), (4), p. 56, and Comtet §1.14, [14f],
p. 48.

Item 13.4 is Graham–Knuth–Patashnik (6.77)–(6.78), p. 283, in exactly this form, and
DLMF 24.4.9, p. 590, with $a=0$, $d=1$ (DLMF 24.4.7, p. 589, is the version summed over
$1\le k\le m$). In umbral form it is Gessel 2003, (7.4), p. 414.

Item 13.5 is DLMF 24.4.18 (Raabe's theorem), p. 590, and Arakawa–Ibukiyama–Kaneko,
Proposition 4.9 (7), p. 56. Roman §4.2, pp. 97–98, also gives it, and Gessel 2003,
Theorem 7.1 (iii), p. 414, gives the case $x=0$.

Item 13.6 is DLMF 24.15.6, p. 596, and Comtet, Chapter 5, Exercise 4, p. 220. Arakawa–Ibukiyama–Kaneko,
Theorem 2.8, p. 35, has the same formula with an extra factor $(-1)^n$, because they take
$B_1=+\frac12$. Roman §4.2, p. 99, also links Bernoulli and Stirling numbers.

Item 13.7 is Roman §4.2, “The Bernoulli Polynomials”, pp. 93–96. That subsection defines
$B_n^{(a)}(x)$ as the Appell sequence for $((e^t-1)/t)^a$ and gives the Appell identity and
$B_n^{(a+b)}(x+y)=\sum_k\binom nkB_k^{(a)}(x)B_{n-k}^{(b)}(y)$ on p. 94. The formula
$B_{n-1}^{(n)}(x)=(x-1)_{n-1}$, which is $B_n^{(n+1)}(x)=(x-1)\cdots(x-n)$ after a shift of
index, is on p. 96. DLMF 24.16.1 and 24.16.9, p. 596, give the generating function, for
integer order and for Nörlund polynomials respectively. Comtet, Chapter 5, Exercise 18,
pp. 227–228, treats the numbers $B_n^{(r)}$.

Item 13.8 is DLMF 25.6.2 and 25.6.3, p. 605, combined with the sign rule in DLMF 24.2.2,
p. 588. 25.6.3 is stated as $\zeta(-n)=-B_{n+1}/(n+1)$; take $n=2k-1$. The evaluation of
$\zeta(2n)$ is also Graham–Knuth–Patashnik (6.89), p. 286, Arakawa–Ibukiyama–Kaneko,
Corollary 4.12, p. 61, and Comtet, Chapter 1, Exercise 36, p. 89. The value $\zeta(1-m)$ is
Arakawa–Ibukiyama–Kaneko, Theorem 5.4 (2), p. 72. The sign statement is also
Arakawa–Ibukiyama–Kaneko, Corollary 1.16, p. 23.

Item 13.9 is DLMF 24.10.1, p. 593, and Arakawa–Ibukiyama–Kaneko, Theorem 3.1, p. 41.

Item 13.10 is DLMF 24.8.1–24.8.3, p. 592. DLMF 24.8.3 is the complex-exponential form, with
the same ranges as item 13.10: $n=1$ with $0<x<1$, and $n\ge2$ with $0\le x\le1$.
Arakawa–Ibukiyama–Kaneko, Theorem 4.11, p. 59, give the periodic version for $B_k(x-[x])$,
valid for all real $x$ when $k\ge2$ and for $x\notin\mathbb Z$ when $k=1$. Comtet, Chapter 1,
Exercise 36, p. 89, quotes the even case.

Item 13.11 is DLMF 2.10.1, p. 63, in exactly this form; DLMF asks only that $f^{(2m)}$
be absolutely integrable. Arakawa–Ibukiyama–Kaneko, Theorem 5.1, p. 65, give the version with
all $B_{k+1}$ and remainder $\frac{(-1)^{M+1}}{M!}\int B_M(x-[x])f^{(M)}$. Graham–Knuth–Patashnik
(9.67)–(9.68), p. 469, sum over $a\le k<b$; their remark that the remainder vanishes for
polynomials is on p. 470.

### 14. Euler numbers and polynomials

Item 14.1 is DLMF 24.2.6–24.2.9, p. 588; 24.2.6 is written as $2e^t/(e^{2t}+1)=\mathop{\mathrm{sech}}t$,
and 24.2.9 states $E_n=2^nE_n(\frac12)$ and that $E_n$ is an integer. The values are in
Table 24.2.1, p. 589. It is also Comtet §1.14, [14b]–[14d], pp. 48–49, with a table on p. 49,
and Gessel 2003, p. 417.

Item 14.2 is DLMF 24.4.35, p. 590 (derivative), 24.4.2 and 24.4.4, p. 589 (difference
equation and symmetry), and 24.2.10, p. 588 (expansion about $\frac12$). It is also Comtet
§1.14, [14e]–[14g], p. 48, and Roman §4.2, “The Euler Polynomials”, pp. 100–103.

Item 14.3 is DLMF 24.4.8, p. 589; for the version with an arithmetic progression see DLMF
24.4.10, p. 590.

Item 14.4 is DLMF 24.4.23, p. 590, for the first identity. The second identity is DLMF 24.4.26,
p. 590, $E_n(0)=-\frac2{n+1}(2^{n+1}-1)B_{n+1}$, with $n$ replaced by $n-1$. Roman §4.2,
p. 105, gives the equivalent form
$E_n(2x)=\frac{2^{n+1}}{n+1}\bigl(B_{n+1}(x)-B_{n+1}(x+\frac12)\bigr)$.

Item 14.5 is DLMF 24.4.20, p. 590, and Roman §4.2, p. 105.

Item 14.6 is Stanley EC1, Proposition 1.6.1, p. 46, for the generating function. Stanley
defines alternating permutations, $w_1>w_2<w_3>\cdots$, in §1.4, p. 32, and writes $E_n$ for
their number. It is also Comtet, Chapter 6, Exercise 11, pp. 258–259, which states
$A_{2n}=|E_{2n}|$ and the tangent-number formula. The secant series is DLMF 4.19.5, p. 117.
The tangent numbers are DLMF 24.15.3–24.15.4, p. 596, and Graham–Knuth–Patashnik
(6.92)–(6.93), p. 287.

Item 14.7 is Comtet, Chapter 1, Exercise 37, p. 89, in the form
$\sum_{n\ge0}(-1)^n(2n+1)^{-(2k+1)}=\frac{(\pi/2)^{2k+1}}{2(2k)!}|E_{2k}|$. Equivalently it is
DLMF 24.8.4, p. 592, at $x=\frac12$, combined with 24.4.28, p. 590.

### 15. Catalan numbers and tree series

Item 15.1: the recurrence is Stanley Catalan, equation (1.1), p. 3, Aigner, §3.1, equation (12), p. 101, and Graham–Knuth–Patashnik, (7.66), p. 358; the quadratic equation and closed form of C(x) are Stanley Catalan, Proposition 1.3.1, equations (1.3)–(1.4), p. 4, and Aigner, §3.1, equation (13), p. 101; the explicit formula is Stanley Catalan, Theorem 1.4.1, equation (1.6), p. 4 (see also Graham–Knuth–Patashnik, (5.68) and the text following, p. 203). The form C = 1/(1−xC) is Stanley Catalan, solution of item 108, p. 76, and Aigner, §7.3, p. 308. The difference formula C_n = binom(2n,n) − binom(2n,n+1) is the case a = b = 0, c = d = n of the reflection-principle count in Bóna (ed.), Handbook of Enumerative Combinatorics, Ch. 10, Theorem 10.3.1, equation (10.8), p. 594; Stanley Catalan, Problem A2, p. 102, derives C_n by the same reflection argument in the form (m−n)/(m+n)·binom(m+n,n).

Item 15.2 is Stanley Catalan, Theorem 1.5.1, p. 8 (triangulations of an (n+2)-gon, binary trees with n vertices, plane trees with n+1 vertices, ballot sequences, Dyck paths), together with the list in Chapter 2: items 1 (triangulations, p. 15), 4 and 6 (binary trees, plane trees, p. 16), 25 (Dyck paths, p. 20), 77 (ballot sequences, p. 32), 116 (312-avoiding permutations, p. 37; the solution on p. 79 gives the reversal–complement bijection with 231-avoiding permutations), 159 (noncrossing partitions of [n], p. 43) and 168 (standard Young tableaux of shape (n,n), p. 44).

Item 15.3: the ballot count is Stanley Catalan, Problem A2(b), p. 102 (lattice paths from (0,0) to (m,n), m > n, meeting y = x only at the origin, counted by (m−n)/(m+n)·binom(m+n,n)), and the case m = 2, l = a − b of the generalised Raney lemma in Graham–Knuth–Patashnik, §7.5, p. 363. The Narayana statements are Stanley Catalan, Problem A46(a), pp. 124–125 (N(n,k) counts ballot sequences of length 2n with k occurrences of a 1 followed by −1, that is, Dyck paths with k peaks, and Σ_k N(n,k) = C_n).

Item 15.4 is Graham–Knuth–Patashnik, (5.59)–(5.60), pp. 200–201 (B_t(z)^{1−t} − B_t(z)^{−t} = z, equivalently B_t = 1 + zB_t^t, and B_t(z)^r = Σ_k binom(tk+r,k)·r/(tk+r)·z^k for all real r, with the remark on the case tk + r = 0), together with (7.67)–(7.69), p. 362, and the generalised Raney lemma, p. 363 ([z^n]G(z)^l for G = 1 + zG^m). It also follows from Stanley EC2, Theorem 5.4.2, equation (5.55), p. 39, with G(x) = (1+x)^s. The s-ary tree count is Graham–Knuth–Patashnik, (7.67), p. 362 (as m-Raney sequences, with the m-ary operation interpretation in the margin), and Stanley Catalan, Problem A14(a)–(b), p. 108 (C_{n,k} = binom((k+1)n, n)/(kn+1) counts (k+1)-ary trees with n vertices).

Item 15.5: the weighted statement is the second proof of the Lagrange inversion formula in Stanley EC2, §5.4, equations (5.58)–(5.62), pp. 40–41 (f = Σ_n s_n x^n with s_n the sum over plane trees with n vertices of ∏ t_{deg v}, satisfying f = xG(f) with G = t_0 + t_1x + ···). The count by type is Stanley EC2, Theorem 5.3.10, p. 36, at k = 1, with Example 5.3.11, p. 37.

Item 15.6: Stanley EC2, Proposition 5.3.1, p. 24 (y = R(x) satisfies y = xe^y), and Proposition 5.3.2, p. 26 (p_S(n) = kn^{n−k−1} for a k-set S of roots, p_k(n) = binom(n−1,k−1)n^{n−k}, r(n) = n^{n−1}, t(n) = n^{n−2}); see also Example 5.4.4, equation (5.66), p. 44. The degree-sequence count is Bóna (ed.), Handbook of Enumerative Combinatorics, Ch. 4, §4.5.1, p. 311, with the generating polynomial (4.14), p. 312, and Pitman, §10.1, p. 208 (Cayley's multinomial expansion, where "degree $n_i-1$" is a misprint for $n_i+1$), where the forest volume formula (10.1)–(10.3), p. 208, also gives |for(S,R)| = |R|·|S|^{|S|−|R|−1} and the k-forest count. Stanley EC2, Theorem 5.3.4, p. 30, is the companion count of planted forests by out-degree sequence.

Item 15.7: the equation for rooted unlabelled trees is Flajolet–Sedgewick, equation (73), p. 71, and Bergeron–Labelle–Leroux, §4.1, equation (3)(b), p. 278. Otter's formula for free trees is Flajolet–Sedgewick, equation (57), p. 481 (justified in Note VII.26, pp. 481–482), Bergeron–Labelle–Leroux, §4.1, equation (5), p. 279, with the dissymmetry theorem, Theorem 1, equation (7), p. 280, and Bóna (ed.), Handbook of Enumerative Combinatorics, Ch. 4, Theorem 4.3.6 and the formula following it, pp. 293–294.

### 16. Coefficient asymptotics

Item 16.1 is Flajolet–Sedgewick, Theorem IV.7 (Exponential Growth Formula), p. 244, with
equation (17) and Note IV.14 there for $\limsup|f_n|^{1/n}=1/R$. Pringsheim's theorem is
Flajolet–Sedgewick, Theorem IV.6, p. 240 (with Theorem IV.5 on the same page for a boundary
singularity in general). See also Melczer, Propositions 2.1 and 2.2, pp. 29–30, and
Proposition 2.4 (Vivanti–Pringsheim), p. 32.

Item 16.2 is Flajolet–Sedgewick, Theorem IV.10, p. 258, and Melczer, Proposition 2.3, p. 30.

Item 16.3 is Flajolet–Sedgewick, Theorem VI.1, p. 381, for the standard scale, Definition VI.1,
p. 389, for $\Delta$-domains, Theorem VI.3 (big-Oh and little-oh transfer), p. 390, and
Corollary VI.1 ($\sim$-transfer), p. 392.

Item 16.4 is Flajolet–Sedgewick, Theorem VI.6 (Singular Inversion), pp. 404–405. Conditions
(H1) and (H2), equations (35)–(36), are on pp. 402–403. The constant there is
$\sqrt{\varphi(\tau)/(2\varphi''(\tau))}\,\rho^{-n}/\sqrt{\pi n^3}$, as in item 16.4.
The examples are rows of Figure VI.10, p. 406: “binary”, $\varphi=(1+u)^2$, gives
$4^n/\sqrt{\pi n^3}$, and “Cayley”, $\varphi=e^u$, gives $e^n/\sqrt{2\pi n^3}$.

Item 16.5 is DLMF 5.11.1, p. 140, with $\ln n!=\ln n+\ln\Gamma(n)$. Graham–Knuth–Patashnik give
the general-$m$ expansion of $\sum_{1\le k<n}\ln k$ and (9.91) on p. 481, and show that
$e^\sigma=\sqrt{2\pi}$ on p. 488. Flajolet–Sedgewick, Proposition VIII.1, p. 557, give the
equivalent expansion of $1/n!$.

Item 16.6 is Flajolet–Sedgewick, Proposition VIII.6, equation (72), p. 578, and DLMF 27.14.8,
p. 646, in the form $p(n)\sim e^{K\sqrt n}/(4n\sqrt3)$ with $K=\pi\sqrt{2/3}$.

### Supplementary references

Several local copies support the synopsis without being cited above.
Bóna's *Introduction to Enumerative and Analytic Combinatorics* (3rd ed.,
2025) and Cameron's *Notes on Counting* are textbook accounts of the material
of sections 4, 7 and 15. Askey's *Theory and Application of Special Functions*
(1975) contains survey chapters on hypergeometric and orthogonal polynomials.
Krattenthaler's *Advanced Determinant Calculus: A Complement* collects
determinant evaluations of binomial and factorial matrices, and Cappell–Miller
extend Kirchhoff's tree counts to simplicial complexes. Di Bucchianico–Loeb's
survey gives the history and bibliography of the umbral calculus.

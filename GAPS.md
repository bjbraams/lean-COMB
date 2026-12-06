# Principal gaps in combinatorial enumeration and formal series

This file belongs to the project *Combinatorial Enumeration*, which describes
the combinatorial enumeration, finite sums and formal series expected of
graduate students and beginning researchers and compares it with the results
proved in the Lean libraries Mathlib and TauCeti. The
[mathematical synopsis](SYNOPSIS.md) describes the subject in 120 numbered
statements in 16 sections, with a reference guide to the
[bibliography](COMB-bib.md). The [coverage inventory](STRUCTURE.md) records
how far Mathlib and TauCeti cover those statements, with declarations, source
locations and hypotheses.

This catalogue selects **76 principal theorem statements and theorem
families** from the 120 synopsis statements for which Lean code would be a
genuine addition to the combined Mathlib and TauCeti core. The emphasis is
on the central theorems of each section, the results that organize its
theory, and the results that many others depend on. The catalogue does not
attempt to list every omitted lemma or every result in the reference books.

The comparison uses Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
(16 November 2026) and TauCeti at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`
(19 November 2026), and rests on the coverage inventory, which was checked by
source inspection on 5 December 2026. Only completed proofs count as
library results; admissions, roadmap text and Mathlib's `Archive/` do not.
Library results are described here in words; [STRUCTURE.md](STRUCTURE.md)
gives the declaration names and full hypotheses.

Statements are selected principally for requiring substantial mathematical
work beyond the combined libraries. A missing named declaration, a routine
specialization, finite algebraic bookkeeping, or repackaging in a new
definition does not by itself qualify. Some central theorems that neither
library states are nevertheless selected although they follow from existing
results by a comparatively short argument; their assessments sketch that
argument. These are 1.7, 1.8, 3.3, 4.2, 4.3, 4.5, 5.4, 5.6, 6.5, 7.2, 7.3,
7.4, 9.2, 10.8, 12.1, 12.2, 13.6, 14.4, 14.7, 15.2, 16.1 and 16.5, in each
case for the part delimited in the assessment. Entries partly covered in the
sense of [STRUCTURE.md](STRUCTURE.md) are selected when the missing part is
substantial, and their assessments say what is present. Section 16 is
analytic and the algorithmic items 6.3 and 6.4 concern decision procedures;
they are selected for the theorems that underlie them, since these are the
standard means by which generating functions yield closed forms and
asymptotic counts.

Numbers retain the synopsis provenance: **7.4** means statement 4 of section
7 of the synopsis. They are deliberately nonconsecutive. Statements have
occasionally been reformulated to stand alone, without dropping any
hypothesis of the synopsis statement; secondary conclusions are sometimes
omitted, and the assessment then delimits the selected gap. Each section
links to its part of the synopsis and of the coverage inventory; the
synopsis also supplies the reference guide. The **numbered assertions**, at
the scope specified in each assessment, are the selected gaps. Counts refer
to selected statements or families, not to independent theorems or
percentages of a subject.

The synopsis statements not selected are the covered statements 1.1, 1.2,
1.4, 1.5, 2.1, 2.3, 2.4, 2.7, 5.1, 10.2, 13.1, 13.3, 13.4, 13.5 and 13.9; the
partly covered statements 1.3, 1.6, 2.2, 4.1, 5.2, 5.3, 5.5, 7.6, 10.1, 10.3,
10.10, 11.10, 13.2, 13.8, 13.10, 13.11 and 15.1, whose missing parts are short
consequences of library results, routine specializations or coefficient
bookkeeping (13.10 lacks only the conditionally convergent sawtooth series for
$n=1$); and the statements 7.7, 7.8, 7.10, 7.11, 8.2, 8.4, 9.3, 9.4, 12.4,
12.6, 14.3 and 14.5. Of these, 7.7 follows from two TauCeti results on
falling factorials; 7.8 is a formal symmetry of the recurrences extended to
$\mathbb Z$; 7.10 and 7.11 follow from 7.1, 7.3 and 7.5; 8.2 follows from the
bivariate generating function of 7.5; 8.4 follows from 8.3 together with 7.5,
9.3 and 15.6; 9.3 follows from 9.1; 9.4 is an instance of 11.8; 12.4 consists
of specializations of 12.1 and 12.2; 12.6 is the case $\varphi=t/f$ of 3.1;
and 14.3 and 14.5 follow from 14.2 and 14.1.

## Where the largest gaps lie

Of the 120 synopsis statements, 15 are covered and 41 partly covered by the
libraries together; the remaining 64 are not covered. The coverage is
uneven. The algebra of formal power and Laurent series and the theory of
Bernoulli numbers and polynomials are well represented, and partitions and
Catalan numbers have substantial footholds. Lagrange inversion, the
finite operator calculus with Appell and Sheffer sequences, Riordan arrays,
Lah and Eulerian numbers, Bell polynomials, Euler numbers and polynomials,
the enumeration of labelled trees, $q$-series identities beyond the
pentagonal number theorem, hypergeometric summation and coefficient
asymptotics are absent or nearly so. Combinatorial numbers that the libraries
do define, such as the Stirling and Bell numbers, are defined by recurrences,
and their combinatorial meaning is not proved. The foundation on which
further work would rest is nevertheless substantial. Mathlib contributes:

* formal series: power series in one and several variables with units,
  order, the coefficientwise topology and the $x$-adic completion, the
  derivative, substitution with associativity and the chain rule,
  compositional inverses, the exponential, $\log(1+x)$ and the binomial
  series, and Laurent series as Hahn series with their localization and
  fraction-field descriptions;
* combinatorics: generalized binomial coefficients in binomial rings with
  Pascal, negation and Chu–Vandermonde identities, rising and falling
  factorial polynomials, forward differences with the Gregory–Newton formula,
  linear recurrences, inclusion–exclusion, derangements, incidence algebras
  with Möbius inversion, the Stirling, Bell and Catalan numbers by their
  recurrences, Dyck words and binary trees, restricted partitions with
  Glaisher's theorem and the formal pentagonal number theorem;
* special functions and analysis: the Bernoulli numbers in both conventions
  and the Bernoulli polynomials with their generating functions, Faulhaber's
  formula, the multiplication theorem, the Fourier series, the theorem of von
  Staudt and Clausen and the values of $\zeta$; the probabilists' Hermite
  polynomials; the Gaussian hypergeometric series; the Cauchy–Hadamard
  formula, Cauchy's integral formula, Euler's limit formula for $\Gamma$, and
  Stirling's formula to leading order; and the analytic Faà di Bruno formula.

TauCeti adds:

* the residue calculus of Laurent series, with integration by parts, the
  logarithmic derivative and the change-of-variables formula; the Puiseux
  field as an algebraic closure of $K((x))$; D-finite series with their
  equivalence to P-recursive sequences; formal $\exp$ and $\log$ as inverse
  bijections; the group of formal coordinates under composition; infinite
  products of power series; Hensel lifting over $R[[t]]$;
* the exponential-polynomial solution of linear recurrences, the converse of
  Möbius inversion and Weisner's theorem, the binomial-polynomial basis,
  Chu–Vandermonde in Pochhammer form, the expansion of powers in falling
  factorials in every ring with its forward-difference form, and Boole's
  formula $E^a=e^{aD}$;
* noncrossing partitions counted by Catalan and Narayana numbers, the ballot
  formula, symmetric quantum binomials, conjugate partitions and the
  hook-length formula; the Euler–Maclaurin formula of every order, Stirling's
  formula for $\log\Gamma$ on sectors, and the Dedekind eta transformation law.

For local development the natural order follows the dependencies among the
gaps. Lagrange inversion (section 3) rests directly on TauCeti's residue
calculus and is used by the enumeration of trees (section 15), by the Riordan
group (section 12) and by the analysis of implicit tree functions (16.4). The
finite operator calculus (section 11) organizes the connection constants of
sections 7 and 9, the Appell sequences of sections 13 and 14, and the
exponential Riordan arrays of 12.5. The Stirling, Bell and Lah material
(sections 7–9) needs only the existing recurrences, factorial polynomials and
formal exponential, together with the combinatorial interpretations.

## 1. Formal power series

Mathlib supplies the ring of formal power series with the polynomial inclusion, the integral-domain property, the additive order, summation in the coefficientwise topology, the completion of the polynomial ring along the ideal of variables, the unit criterion, the discrete-valuation-ring structure over a field, the formal derivative with the inverse and chain rules, substitution as an algebra homomorphism with associativity, compositional inverses for series with unit linear coefficient, the exponential, $\log(1+x)$ and the binomial series. TauCeti adds the converse of the reversion criterion, the group of formal coordinates, infinite products over arbitrary index sets, the inverse bijections $\exp$ and $\log$ between $xK[[x]]$ and $1+xK[[x]]$ with $\log(fg)=\log f+\log g$, $n$-th roots of units over fields, and Hensel lifting of simple roots over $R[[t]]$. Items 1.1, 1.2, 1.4 and 1.5 are covered. Items 1.3, 1.6, 1.7, 1.8, 1.9 and 1.10 are partly covered: the derivative rules and an antiderivative, the $\exp$–$\log$ inverse pair, the binomial series with $(1+x)^a(1+x)^b=(1+x)^{a+b}$ and roots over fields, the equation $Dy=y$, the multivariate unit criterion and substitution, and the implicit function theorem for monic polynomial equations are present. Missing are the identification of the binomial series with $\exp(a\log(1+x))$ and the rule $((1+x)^a)^b=(1+x)^{ab}$, uniqueness of roots, formal differential equations, the multivariate formal inverse function theorem, and the general formal implicit function theorem.

Sources: [mathematical synopsis](SYNOPSIS.md#1-formal-power-series); [coverage inventory](STRUCTURE.md#1-formal-power-series).

* **1.7. Powers and roots.** Let $K$ be a $\mathbb Q$-algebra, and for $a\in K$ set
  $(1+x)^a=\exp(a\log(1+x))$. Then $(1+x)^a=\sum_{n\ge0}\binom anx^n$,
  $(1+x)^a(1+x)^b=(1+x)^{a+b}$, and $((1+x)^a)^b=(1+x)^{ab}$. For every
  $f\in1+xK[[x]]$ and every integer $m\ge1$ there is a unique $g\in1+xK[[x]]$
  with $g^m=f$. Mathlib defines the binomial series by its coefficients over a
  binomial ring and proves the addition rule; TauCeti proves the existence of
  $m$-th roots of units over fields in which $m$ is invertible. The selected gap
  is the identification with $\exp(a\log(1+x))$, the rule
  $((1+x)^a)^b=(1+x)^{ab}$, and existence and uniqueness of roots over
  $\mathbb Q$-algebras. A short argument: both $\exp(a\log(1+x))$ and the
  binomial series $B_a$ have constant term $1$ and satisfy $(1+x)Dy=ay$, the
  first by the chain rule and $D\log(1+x)=1/(1+x)$, the second by the
  coefficient recurrence $(n+1)\binom a{n+1}+n\binom an=a\binom an$; the
  quotient of two such solutions has derivative $0$ and constant term $1$, so
  they agree by uniqueness of series with given derivative and constant term.
  Then $\log((1+x)^a)=a\log(1+x)$, which gives $((1+x)^a)^b=(1+x)^{ab}$, and
  for roots put $g=\exp(\tfrac1m\log f)$; any $g\in1+xK[[x]]$ with $g^m=f$ has
  $m\log g=\log f$, and injectivity of $\log$ on $1+xK[[x]]$ gives uniqueness.

* **1.8. Formal differential equations.** Let $K$ be a $\mathbb Q$-algebra. For
  $a\in K[[x]]$ and $c\in K$, the equation $Dy=ay$ has the unique solution
  $y=c\exp(\int a)$ with $y(0)=c$, where $\int a$ is the antiderivative with
  constant term $0$. For $F\in K[[x,y]]$ the equation $Dy=F(x,y)$ has a unique
  solution $y\in xK[[x]]$. Mathlib proves the case $a=1$, $c=1$: $\exp$ is the
  unique series with $Dy=y$ and $y(0)=1$. The libraries supply substitution,
  the chain rule, antiderivatives through TauCeti's derivative of
  $\sum s_nX^n/n$, and uniqueness of series with given derivative and constant
  term. A short argument for the linear equation: $y=c\exp(\int a)$ satisfies
  $Dy=ay$ by the chain rule, and for any solution $z$ the series
  $z\exp(-\int a)$ has derivative $0$, hence is the constant $z(0)$. The
  equation $Dy=F(x,y)$ needs the coefficient recursion
  $(n+1)[x^{n+1}]y=[x^n]F(x,y)$, whose right side depends only on
  $[x^0]y,\ldots,[x^n]y$, and a proof that the resulting series solves the
  equation; this part is the main gap.

* **1.9. Several variables.** $K[[x_1,\ldots,x_m]]$ is defined in the same way.
  A series is a unit if and only if its constant term is a unit, and series
  $g_1,\ldots,g_m$ with zero constant terms may be substituted for the
  variables. The substitution has a compositional inverse if and only if the
  Jacobian matrix of $(g_1,\ldots,g_m)$ at $0$ is invertible over $K$. Mathlib
  proves the unit criterion and constructs multivariate substitution with
  associativity. The selected gap is the formal inverse function theorem: the
  Jacobian criterion for a compositional inverse of a substitution in
  $m$ variables, in both directions.

* **1.10. Implicit function theorem.** Let $a\in K[[x,y]]$ with $a(0,0)=0$ and
  $\partial_ya(0,0)$ a unit of $K$. Then there is a unique $f\in xK[[x]]$ with
  $a(x,f)=0$. TauCeti proves the case where $a$ is a monic polynomial in $y$
  over $K[[x]]$, by Hensel lifting of a simple root, and the formal inverse of
  a one-dimensional formal group law; it also has the perturbation lemma that
  controls the effect of changing a substituted series in degree $m$. The
  selected gap is the statement for arbitrary $a\in K[[x,y]]$.

## 2. Formal Laurent series, residues, and algebraic and D-finite series

Mathlib supplies Laurent series as Hahn series over $\mathbb Z$, their identification with the localization of power series at $x$ and, over a field, with the fraction field, the $x$-adic valuation, the coefficientwise derivative, and the subalgebra of elements algebraic over a domain. TauCeti supplies the residue calculus: vanishing residue of derivatives, integration by parts, the derivative criterion over characteristic-zero division rings, the residue of the logarithmic derivative, and the change-of-variables formula $\mathop{\mathrm{res}}((f\circ g)\,Dg)=k\mathop{\mathrm{res}}f$ for $g$ of order $k$. It also defines D-finite series with the equivalence to P-recursive sequences and closure under sums and products, and proves that the Puiseux field is an algebraic closure of $K((x))$. Items 2.1, 2.3, 2.4 and 2.7 are covered. Items 2.2, 2.5 and 2.6 are partly covered: the residue identities over commutative rings and the derivative criterion over characteristic-zero division rings, the subring of algebraic series, and the D-finite–P-recursive equivalence with closure under sums and products are present. Missing are Hadamard products and diagonals of rational and algebraic series, the closure of D-finite series under Hadamard products and algebraic substitution, and the theorem that algebraic series are D-finite.

Sources: [mathematical synopsis](SYNOPSIS.md#2-formal-laurent-series-residues-and-algebraic-and-d-finite-series); [coverage inventory](STRUCTURE.md#2-formal-laurent-series-residues-and-algebraic-and-d-finite-series).

* **2.5. Algebraic series.** Let $K$ be a field. A series $f\in K[[x]]$ is
  algebraic if $P(x,f)=0$ for some nonzero polynomial $P\in K[x,y]$, and
  rational if it is a quotient of polynomials. The algebraic series form a
  subring of $K[[x]]$ containing the rational series. The Hadamard product of
  two rational series is rational, and over a field of characteristic $0$ the
  Hadamard product of a rational and an algebraic series is algebraic. The
  diagonal $\sum_na_{nn}x^n$ of a rational series $\sum a_{mn}x^my^n$ in two
  variables is algebraic. The subring of algebraic series is an instance of
  Mathlib's subalgebra of algebraic elements over the domain $K[x]$, and the
  inclusion of rational series is immediate. TauCeti proves Christol's theorem
  over finite fields. The selected gap is the closure of rational series under
  Hadamard product, the rational–algebraic Hadamard product theorem, and the
  algebraicity of diagonals of bivariate rational series; neither library
  defines Hadamard products or diagonals.

* **2.6. D-finite series and P-recursive sequences.** Let $K$ be a field of
  characteristic $0$. A series $f$ is D-finite if it satisfies
  $\sum_{i=0}^dp_i(x)D^if=0$ with polynomial coefficients, not all zero. A
  sequence $(a_n)$ is P-recursive if it satisfies
  $\sum_{j=0}^eq_j(n)a_{n+j}=0$ for all $n\ge0$ with polynomial coefficients,
  $q_e\ne0$. A series is D-finite if and only if its coefficient sequence is
  P-recursive. D-finite series are closed under sums, products and Hadamard
  products, and under substitution of an algebraic series with zero constant
  term; every algebraic series is D-finite. TauCeti defines D-finite series
  over a field (with nonzero leading coefficient, equivalent to the condition
  "not all zero"), proves the equivalence with P-recursive coefficient
  sequences, and proves closure under sums, products and differentiation. The
  selected gap is closure under Hadamard products and under substitution of
  algebraic series with zero constant term, and the theorem that algebraic
  series are D-finite.

## 3. Lagrange inversion

Neither library states any form of Lagrange inversion or the cycle lemma. Mathlib supplies the compositional inverse of a series with unit linear coefficient, substitution with the chain rule, and multivariate substitution and partial derivatives. TauCeti supplies the residue calculus of section 2 (the change-of-variables formula for residues, integration by parts, and the residues of $\varphi^n\varphi'$) and the coefficient identity $[x^{n+1}]v^{n+1}=[x^n]v^nv'$ over every commutative semiring. No entry of the section is covered or partly covered.

Sources: [mathematical synopsis](SYNOPSIS.md#3-lagrange-inversion); [coverage inventory](STRUCTURE.md#3-lagrange-inversion).

* **3.1. Lagrange inversion formula.** Let $K$ be a $\mathbb Q$-algebra and
  $\varphi\in K[[x]]$. There is a unique series $f\in xK[[x]]$ with
  $f=x\,\varphi(f)$. For every $H\in K[[x]]$ and $n\ge1$,
  $[x^n]H(f)=\frac1n[x^{n-1}]H'(x)\varphi(x)^n$, and in particular
  $[x^n]f^k=\frac kn[x^{n-k}]\varphi(x)^n$ for $1\le k\le n$. If $\varphi(0)$
  is a unit, the last formula holds for every integer $k$ and $H$ may be a
  Laurent series. The libraries supply only ingredients: Mathlib's
  compositional inverse, which yields $f$ as the inverse of $x/\varphi(x)$
  when $\varphi(0)$ is a unit, and TauCeti's residue calculus. Over a field of
  characteristic $0$ with $\varphi(0)\ne0$, the formula follows from 3.3 with
  $g=x/\varphi(x)$; the selected gap includes existence and uniqueness of $f$
  for arbitrary $\varphi$ and the formula over $\mathbb Q$-algebras without a
  unit hypothesis, for instance through the universal case with indeterminate
  coefficients.

* **3.2. Second form.** In the setting of 3.1, for all $n\ge0$,
  $[x^n]\dfrac{H(f)}{1-x\varphi'(f)}=[x^n]H(x)\varphi(x)^n$. The libraries
  supply only the ingredients listed for 3.1, with the chain rule for
  substitution.

* **3.3. Residue form (Lagrange–Bürmann).** Let $K$ be a field of
  characteristic $0$, let $g\in xK[[x]]$ have $[x^1]g\ne0$, and let $\bar g$
  be its compositional inverse. For every $H\in K((x))$ and every nonzero
  integer $n$, $n\,[x^n]H(\bar g)=[x^{-1}]H'(x)\,g(x)^{-n}$. Mathlib supplies
  $\bar g$; TauCeti supplies Laurent substitution, the residue
  change-of-variables formula for series of order one, and integration by
  parts. A short argument: $[x^n]H(\bar g)=\mathop{\mathrm{res}}(x^{-n-1}H(\bar g))$.
  Substituting $g$, which has order one, preserves residues of the form
  $F\,dx$ after multiplication by $Dg$, and $H(\bar g)\circ g=H$, so
  $[x^n]H(\bar g)=\mathop{\mathrm{res}}(g^{-n-1}H\,Dg)$. Since
  $D(g^{-n})=-n\,g^{-n-1}Dg$, integration by parts gives
  $n\mathop{\mathrm{res}}(g^{-n-1}H\,Dg)=-\mathop{\mathrm{res}}(H\,D(g^{-n}))
  =\mathop{\mathrm{res}}(g^{-n}DH)$.

* **3.4. Multivariate Lagrange inversion (Good).** Let
  $\varphi_1,\ldots,\varphi_m\in K[[x_1,\ldots,x_m]]$ have unit constant terms,
  and let $f=(f_1,\ldots,f_m)$ be the unique series with zero constant terms
  and $f_i=x_i\varphi_i(f)$. For $H\in K[[x_1,\ldots,x_m]]$ and every
  multi-index $\mathbf n$,
  $[x^{\mathbf n}]H(f)=[x^{\mathbf n}]\,H(x)\,\varphi(x)^{\mathbf n}
  \det\bigl(\delta_{ij}-\frac{x_j}{\varphi_i(x)}\frac{\partial\varphi_i(x)}{\partial x_j}\bigr)$,
  where $\varphi^{\mathbf n}=\prod_i\varphi_i^{n_i}$. The libraries supply
  multivariate substitution, partial derivatives and determinants; the
  existence and uniqueness of $f$ (a case of 1.9) and the formula are absent.

* **3.5. Cycle lemma (Raney).** If $a_1,\ldots,a_m$ are integers with sum $1$,
  exactly one of the $m$ cyclic shifts has all of its partial sums positive.
  More generally, if each $a_i\le1$ and the sum is $k\ge1$, exactly $k$ of the
  cyclic shifts have all partial sums positive. With weights on the entries
  this gives a combinatorial proof of $[x^n]f^k=\frac kn[x^{n-k}]\varphi^n$ in
  3.1. Mathlib supplies list rotation and nothing more. The lemma is
  elementary but it is the combinatorial engine of tree and lattice-path
  enumeration (sections 4 and 15), which is why it is selected; the selected
  gap is the two counting statements, with the weighted consequence for 3.1
  as part of the gap.

## 4. Generating functions and the symbolic method

Mathlib supplies the coefficient calculus of formal power series, including the Cauchy product, the geometric series and powers of $(1-x)^{-1}$, the formal derivative, and over a $\mathbb Q$-algebra the exponential and logarithm series with substitution. It also has linear recurrences with constant coefficients and their solution spaces, inclusion–exclusion for finite unions, the derangement numbers with their alternating-sum formula, the incidence algebra of a locally finite order with Möbius inversion when a bottom or top element exists, the number-theoretic Möbius inversion over divisors, and the Euler-product generating function of weighted integer partitions. TauCeti adds the exponential-polynomial closed form of solutions of linear recurrences, partial sums as convolution with the geometric series, the coefficients of $xD$, the converse direction of Möbius inversion under finiteness of principal order ideals, Weisner's theorem, and the formal logarithm as a bijection that turns products into sums. Items 4.1, 4.2, 4.3 and 4.4 are partly covered: the ordinary-generating-function operations, the equivalence between a linear recurrence and the exponential-polynomial form, the derangement formula, and the invertibility of the zeta function with Möbius inversion in the presence of a bottom element are present. Missing are the exponential-generating-function operations, the equivalence between rational generating functions and linear recurrences, binomial and subset inversion, the Möbius functions of the standard lattices, the exponential and compositional formulas, and the symbolic method for labelled and unlabelled classes.

Sources: [mathematical synopsis](SYNOPSIS.md#4-generating-functions-and-the-symbolic-method); [coverage inventory](STRUCTURE.md#4-generating-functions-and-the-symbolic-method).

* **4.2. Rational generating functions.** Let $K$ be a field, $d\ge1$,
  $\alpha_1,\ldots,\alpha_d\in K$ with $\alpha_d\ne0$, and
  $Q(x)=1+\alpha_1x+\cdots+\alpha_dx^d$. For $f\colon\mathbb N\to K$ the following
  are equivalent: $\sum_nf(n)x^n=P(x)/Q(x)$ for a polynomial $P$ of degree less
  than $d$; and $f(n+d)+\alpha_1f(n+d-1)+\cdots+\alpha_df(n)=0$ for all $n\ge0$.
  When $K$ is algebraically closed of characteristic $0$ and
  $Q(x)=\prod_{i=1}^r(1-\gamma_ix)^{d_i}$ with distinct nonzero $\gamma_i$, these
  conditions are also equivalent to $f(n)=\sum_iP_i(n)\gamma_i^n$ with polynomials
  $P_i$ of degree less than $d_i$. In particular, if $f$ is a polynomial of degree
  $d$, then $\sum_nf(n)x^n=P(x)/(1-x)^{d+1}$ with $\deg P\le d$ and $P(1)\ne0$.
  TauCeti proves the equivalence of the recurrence with the exponential-polynomial
  form, for a characteristic polynomial that splits and has nonzero constant
  term over a field of characteristic $0$; Mathlib supplies the solution space of
  a linear recurrence and the coefficients of $(1-x)^{-(d+1)}$. The selected gap
  is the equivalence with $P/Q$, the passage between $Q$ and the characteristic
  polynomial, and the polynomial case. A short argument: the coefficient of
  $x^{n+d}$ in $Q(x)\sum_mf(m)x^m$ is the left side of the recurrence at $n$, so
  the product is a polynomial of degree less than $d$ exactly when the recurrence
  holds. The characteristic polynomial $X^d+\alpha_1X^{d-1}+\cdots+\alpha_d$ is
  the reversal $X^dQ(1/X)$; its roots with multiplicities are the $\gamma_i$ with
  the $d_i$, and its constant term is $\alpha_d\ne0$, so the third condition is
  TauCeti's closed form. For a polynomial $f$ of degree $d$, Mathlib's
  $\Delta^{d+1}f=0$ is the recurrence for $Q=(1-x)^{d+1}$. Writing
  $f(n)=\sum_{j=0}^dh_j\binom{n+d-j}d$ gives $P=\sum_jh_jx^j$ through the
  coefficients of $(1-x)^{-(d+1)}$, and $P(1)=\sum_jh_j=d!$ times the leading
  coefficient of $f$, which is nonzero in characteristic $0$.

* **4.3. Inclusion–exclusion and binomial inversion.** For functions $f,g$ on the
  subsets of a finite set, $g(T)=\sum_{U\supseteq T}f(U)$ for all $T$ if and only
  if $f(T)=\sum_{U\supseteq T}(-1)^{|U\setminus T|}g(U)$ for all $T$. For sequences,
  $b_n=\sum_k\binom nka_k$ for all $n$ if and only if
  $a_n=\sum_k(-1)^{n-k}\binom nkb_k$ for all $n$; for exponential generating
  functions this is $B(x)=e^xA(x)$. The number of derangements of $[n]$ is
  $D_n=n!\sum_{k=0}^n(-1)^k/k!$, with exponential generating function
  $e^{-x}/(1-x)$. The derangement formula is present in Mathlib, as is
  inclusion–exclusion for unions of finite sets and Möbius inversion on the
  Boolean lattice with an unevaluated Möbius function. The selected gap is the
  subset inversion, binomial inversion, the exponential-generating-function form
  and the generating function of derangements. A short argument: substituting one
  side into the other leaves the inner sum
  $\sum_{T\subseteq V\subseteq U}(-1)^{|U\setminus V|}$, which is the alternating
  sum over the subsets of $U\setminus T$ and equals $[T=U]$ by Mathlib's
  alternating powerset sum. Binomial inversion is the subset inversion for
  functions that depend only on $|T|$, read on $[n]$. The coefficient of
  $x^n/n!$ in $e^xA(x)$ is $\sum_k\binom nka_k$. Classifying the permutations of
  $[n]$ by their fixed points gives $n!=\sum_k\binom nkD_k$, hence
  $e^xD(x)=(1-x)^{-1}$.

* **4.4. Möbius inversion.** On a locally finite poset $P$ the zeta function
  $\zeta(s,t)=[s\le t]$ is invertible in the incidence algebra, with inverse the
  Möbius function $\mu$. For $f,g\colon P\to K$ with every principal order ideal
  finite, $g(t)=\sum_{s\le t}f(s)$ for all $t$ if and only if
  $f(t)=\sum_{s\le t}g(s)\mu(s,t)$ for all $t$. On the Boolean lattice of subsets
  $\mu(S,T)=(-1)^{|T\setminus S|}$; on the divisor lattice $\mu$ is the
  number-theoretic Möbius function; on the lattice of set partitions of $[n]$,
  $\mu(\hat0,\hat1)=(-1)^{n-1}(n-1)!$. Present are the invertibility of $\zeta$
  (Mathlib), the inversion for posets with a bottom element (Mathlib), the
  converse direction with only finite principal order ideals (TauCeti), the
  product formula for $\mu$ (Mathlib), Weisner's theorem (TauCeti), and the
  arithmetic Möbius inversion over divisors (Mathlib). The selected gap is the
  forward direction of the inversion without a bottom element and the three
  evaluations of $\mu$. The set-partition evaluation is substantial: it needs the
  partition lattice as a finite lattice in the sense of the incidence algebra,
  the description of its intervals, and Weisner's recurrence
  $\mu_n=-(n-1)\mu_{n-1}$ obtained from an atom. The Boolean and divisor cases
  follow from the product formula once the lattices are identified with products
  of chains, an identification that the libraries do not make.

* **4.5. Exponential formula.** Let $K$ be a $\mathbb Q$-algebra and
  $g\colon\{1,2,\ldots\}\to K$, and set $f(n)=\sum_\pi\prod_{B\in\pi}g(|B|)$, the
  sum over all set partitions $\pi$ of $[n]$, with $f(0)=1$. Then
  $\sum_{n\ge0}f(n)x^n/n!=\exp\bigl(\sum_{n\ge1}g(n)x^n/n!\bigr)$. Weighting each
  block by $y$ gives $\sum_{n,k}h(n,k)y^kx^n/n!=\exp\bigl(y\sum g(n)x^n/n!\bigr)$,
  where $h(n,k)$ is the sum over partitions with $k$ blocks. More generally, if
  $h(n)=\sum_\pi f(|\pi|)\prod_{B\in\pi}g(|B|)$ with $f(0)=1$, then
  $E_h=E_f\circ E_g$ for the exponential generating functions, where $E_g$ has
  zero constant term (compositional formula). The libraries supply only
  ingredients: the formal exponential and substitution (Mathlib), finite set
  partitions (Mathlib), and the bijection between series of constant term $1$
  and of constant term $0$ given by the formal logarithm and exponential
  (TauCeti). A short argument: splitting off the block that contains $n+1$ gives
  $f(n+1)=\sum_k\binom nkg(k+1)f(n-k)$, which says $F'=G'F$ for the exponential
  generating functions; with $F(0)=1$ this characterizes $F=\exp G$. Restricting
  to $k$ blocks gives $\sum_nh(n,k)x^n/n!=G^k/k!$, which is the $y$-weighted form
  and, summed against $f(k)$, the compositional formula.

* **4.6. Labelled constructions.** For labelled classes with exponential
  generating functions $A$ and $B$ and $A(0)=0$, the disjoint union, labelled
  product, sequence, set and cycle constructions have exponential generating
  functions $A+B$, $AB$, $(1-A)^{-1}$, $\exp A$ and $\log(1-A)^{-1}$. Neither
  library defines labelled combinatorial classes or their constructions; the
  formal exponential and logarithm are present. The gap is the framework itself:
  a notion of labelled class with relabelling, the constructions, and the
  translation of each into an operation on exponential generating functions.

* **4.7. Unlabelled constructions.** For unlabelled classes with ordinary
  generating functions $A$ and $A(0)=0$, the sequence, multiset and set (without
  repetition) constructions have ordinary generating functions $(1-A)^{-1}$,
  $\prod_{n\ge1}(1-x^n)^{-a_n}=\exp\bigl(\sum_{k\ge1}A(x^k)/k\bigr)$ and
  $\prod_{n\ge1}(1+x^n)^{a_n}=\exp\bigl(\sum_{k\ge1}(-1)^{k-1}A(x^k)/k\bigr)$, where
  $a_n=[x^n]A$, and the cycle construction has
  $\sum_{k\ge1}\frac{\phi(k)}k\log(1-A(x^k))^{-1}$ with Euler's totient $\phi$.
  The libraries supply ingredients: the Euler-product generating function of
  weighted partitions and the totient (Mathlib), and the formal logarithm of
  products and of $1-cx$ and the finite products $\prod(1-x^{d_i})^{-1}$
  (TauCeti). No notion of combinatorial class or construction is defined. The
  cycle construction needs, in addition, the count of necklaces through
  Burnside's lemma, which is the substantial part.

## 5. Binomial coefficients and finite differences

Mathlib supplies the binomial theorem, the symmetry, Pascal and Vandermonde
identities for natural numbers, and generalized binomial coefficients in
binomial rings, which include all $\mathbb Q$-algebras and polynomial rings over
them, with Pascal's rule, the negation rule and the Chu–Vandermonde identity. It
also has the falling factorial as a sequence of binomial type, the standard
binomial sums for natural arguments, the forward-difference operator with the
expansion of $\Delta^n$, the Gregory–Newton formula at natural arguments, the
vanishing of high differences of polynomials and $\Delta^dx^d=d!$, telescoping
and Abel summation. TauCeti adds the differences and sums of falling factorials
and the basis of binomial polynomials with unique integral expansions. Item 5.1
is covered. Items 5.2, 5.3, 5.4 and 5.5 are partly covered: the Vandermonde
convolution and the falling factorial, the natural-number sums, all difference
rules except Newton's formula as a polynomial identity, and the summation rules
for natural intervals and falling factorials are present. Missing are the rising
factorial as a sequence of binomial type, two standard sums with a polynomial
upper argument, Newton's interpolation formula, summation by parts in the
$\Delta$ form, and the characterization of integer-valued polynomials.

Sources: [mathematical synopsis](SYNOPSIS.md#5-binomial-coefficients-and-finite-differences); [coverage inventory](STRUCTURE.md#5-binomial-coefficients-and-finite-differences).

* **5.4. Difference operator.** Let $\Delta f(x)=f(x+1)-f(x)$. Then
  $\Delta x^{\underline n}=nx^{\underline{n-1}}$, $\Delta\binom xn=\binom x{n-1}$, and
  $\Delta^nf(x)=\sum_k(-1)^{n-k}\binom nkf(x+k)$. A polynomial $p$ of degree at
  most $d$ satisfies Newton's formula $p(x)=\sum_{k=0}^d\Delta^kp(0)\binom xk$ and
  $\Delta^{d+1}p=0$; moreover $\Delta^dx^d=d!$. All claims except Newton's formula
  are present (Mathlib, with the falling-factorial rule in TauCeti), and Newton's
  formula is present at natural arguments as the Gregory–Newton formula. The
  selected gap is Newton's formula as an identity of polynomials over a
  $\mathbb Q$-algebra, the result on which the calculus of finite differences and
  item 5.6 rest. A short argument: by TauCeti's basis theorem
  $p=\sum_{k\le d}c_k\binom xk$, the first $d+1$ binomial polynomials spanning the
  polynomials of degree at most $d$. Applying $\Delta^j$ with
  $\Delta\binom xk=\binom x{k-1}$ (Pascal's rule in a binomial ring) and evaluating
  at $0$ with $\binom0k=[k=0]$ gives $\Delta^jp(0)=c_j$.

* **5.6. Integer-valued polynomials.** A polynomial $p\in\mathbb Q[x]$ takes
  integer values at all integers if and only if $p=\sum_kc_k\binom xk$ with
  integers $c_k$. The libraries supply the binomial polynomial basis of
  $\mathbb Q[x]$ with unique integral expansions (TauCeti), the compatibility of
  generalized binomial coefficients with ring homomorphisms, and the expansion
  of $\Delta^n$ in shifts (Mathlib); nothing relates integer values to the
  integral span. A short argument: if the $c_k$ are integers, each
  $\binom nk$ with $n\in\mathbb Z$ computed in $\mathbb Q$ is the image of the
  integer binomial coefficient, so $p(n)\in\mathbb Z$. Conversely, Newton's
  formula 5.4 gives $c_k=\Delta^kp(0)=\sum_j(-1)^{k-j}\binom kjp(j)$, an integer.

## 6. Hypergeometric summation

Mathlib defines the Gaussian hypergeometric series ${}_2F_1$ over a field and
the regularized generalized hypergeometric function over $\mathbb C$, with
results on termination, radius of convergence and analyticity, and it has the
Gamma and Beta functions with Euler's Beta integral. TauCeti proves the
terminating Chu–Vandermonde identity in Pochhammer form with denominators
cleared, and in the form ${}_2F_1(-n,b;c;1)=(c-b)_n/(c)_n$ with Mathlib's
${}_2F_1$. Item 6.1 is partly covered: its terminating case is present.
Missing are Gauss's summation theorem, the Pfaff–Saalschütz identity, and
the whole algorithmic theory of hypergeometric summation: the notion of a
hypergeometric term, Gosper's algorithm, Zeilberger's creative telescoping
and the Wilf–Zeilberger method.

Sources: [mathematical synopsis](SYNOPSIS.md#6-hypergeometric-summation); [coverage inventory](STRUCTURE.md#6-hypergeometric-summation).

* **6.1. Chu–Vandermonde.** For $n\in\mathbb N$,
  ${}_2F_1(-n,b;c;1)=(c-b)_n/(c)_n$ whenever $(c)_n\ne0$. This is the terminating
  case of Gauss's sum
  ${}_2F_1(a,b;c;1)=\Gamma(c)\Gamma(c-a-b)/(\Gamma(c-a)\Gamma(c-b))$, valid for
  complex $a,b,c$ with $\mathop{\mathrm{Re}}(c-a-b)>0$ and
  $c\notin\{0,-1,-2,\ldots\}$. The terminating identity is present in TauCeti,
  with denominators cleared over any commutative ring and in the notation of
  Mathlib's ${}_2F_1$ over a topological field of characteristic $0$. The selected
  gap is Gauss's summation theorem. Mathlib supplies the hypergeometric series with
  its radius of convergence $1$, the Gamma function and Euler's Beta integral.
  Gauss's theorem needs, beyond these, convergence of the series at $z=1$ under
  $\mathop{\mathrm{Re}}(c-a-b)>0$ and either Euler's integral representation of
  ${}_2F_1$ or a contiguous relation combined with Abel's limit theorem, which is
  substantial analytic work.

* **6.2. Pfaff–Saalschütz.** For $n\in\mathbb N$,
  ${}_3F_2(-n,a,b;c,1+a+b-c-n;1)=\frac{(c-a)_n(c-b)_n}{(c)_n(c-a-b)_n}$ whenever the
  denominators on both sides are nonzero. The libraries supply the Pochhammer
  symbols with their shift and reflection identities, and the Chu–Vandermonde
  identity (TauCeti); no ${}_3F_2$ evaluation is present. The identity is the
  principal balanced terminating summation and is a prototype for the
  certificate proofs of item 6.5.

* **6.3. Gosper's algorithm.** Given a hypergeometric term $t_k$ over a field of
  characteristic $0$, Gosper's algorithm decides whether there is a
  hypergeometric term $z_k$ with $z_{k+1}-z_k=t_k$, and finds one if it exists.
  When $t_k\ne0$ for infinitely many $k$, every such $z_k$ is $R(k)t_k$ for a
  rational function $R$. Neither library
  defines hypergeometric terms or contains any part of the algorithm. The item
  is algorithmic, but it is selected because its content is a theorem: the
  rationality of $z_k/t_k$, and the reduction, through the Gosper–Petkovšek
  representation of the ratio $t_{k+1}/t_k$, of indefinite hypergeometric
  summation to the existence of a polynomial solution of bounded degree of a
  linear recurrence with polynomial coefficients. Its soundness and completeness
  are the basis of items 6.4 and 6.5.

* **6.4. Zeilberger's creative telescoping.** A proper hypergeometric term has
  the form $F(n,k)=P(n,k)\frac{\prod_i(a_in+b_ik+c_i)!}{\prod_i(u_in+v_ik+w_i)!}z^k$
  with a polynomial $P$, integers $a_i,b_i,u_i,v_i$, and constants $c_i,w_i,z$.
  For such $F(n,k)$ there are $J\ge0$, polynomials $a_0(n),\ldots,a_J(n)$, not all
  zero, and a rational function $R(n,k)$ such that, with $G=RF$,
  $\sum_{j=0}^Ja_j(n)F(n+j,k)=G(n,k+1)-G(n,k)$. Consequently, when $F(n,\cdot)$
  and $G(n,\cdot)$ have finite support for each $n$, the sum $f(n)=\sum_kF(n,k)$
  satisfies $\sum_ja_j(n)f(n+j)=0$. The libraries supply only finite telescoping.
  The existence of the telescoper, by the Wilf–Zeilberger elimination argument
  for proper hypergeometric terms, is the fundamental theorem of definite
  hypergeometric summation; the consequence for $f(n)$ is a short telescoping
  step once the existence is known.

* **6.5. Wilf–Zeilberger pairs.** If $F(n+1,k)-F(n,k)=G(n,k+1)-G(n,k)$ for all
  integers $n\ge0$ and $k$, $G(n,k)\to0$ as $k\to\pm\infty$ for each $n$, and
  $\sum_kF(n,k)$ converges for each $n$, then $\sum_kF(n,k)$ is independent of $n$.
  In the WZ method $F$ is hypergeometric and $G=RF$ with a rational certificate
  $R$, so checking the identity reduces to a rational-function identity. The
  libraries supply finite telescoping only. The lemma is selected because it is
  the certification principle on which the WZ proofs of the identities of this
  section and of section 5 rest. A short argument: summing the hypothesis over
  $-K\le k\le K$ telescopes to
  $\sum_{|k|\le K}(F(n+1,k)-F(n,k))=G(n,K+1)-G(n,-K)$, which tends to $0$; the
  convergence of both series then gives $\sum_kF(n+1,k)=\sum_kF(n,k)$.

## 7. Stirling numbers

Mathlib defines the unsigned Stirling numbers of the first kind and the Stirling numbers of the second kind by their recurrences, with the synopsis boundary values. It proves vanishing above the diagonal, the diagonal values, the values at $k=1$ and $k=n-1$, and the expansion of $n^k$ in falling factorials at natural numbers. It has the rising and falling factorial polynomials, the formal exponential and logarithm, forward differences, symmetric polynomials with Vieta's formulas, and the count of permutations of a given cycle type. TauCeti proves the expansion of powers in falling factorials in every ring and $\Delta^k[t^m](0)=k!\left\{{m\atop k}\right\}$. It sums falling factorials over integer intervals and proves the generating function of the complete homogeneous symmetric polynomials. Items 7.1, 7.2 and 7.6 are partly covered: the recurrences, as definitions; the expansion $x^n=\sum_k\left\{{n\atop k}\right\}x^{\underline k}$; and the values $\left[{n\atop1}\right]$ and $\left[{n\atop n-1}\right]=\left\{{n\atop n-1}\right\}$. Missing are the combinatorial meaning of both kinds, the expansions of factorial powers in powers, the signed numbers and orthogonality, the explicit formula as stated with the surjection count, all generating functions, the Eulerian numbers, and the power-sum, duality, binomial-recurrence and symmetric-function identities.

Sources: [mathematical synopsis](SYNOPSIS.md#7-stirling-numbers); [coverage inventory](STRUCTURE.md#7-stirling-numbers).

* **7.1. Recurrences.** Let $\left[{n\atop k}\right]$ be the number of
  permutations of $[n]$ with $k$ cycles and $\left\{{n\atop k}\right\}$ the
  number of partitions of $[n]$ into $k$ nonempty blocks. For $n\ge0$ and
  $k\ge1$, $\left[{n+1\atop k}\right]=n\left[{n\atop k}\right]+\left[{n\atop k-1}\right]$
  and $\left\{{n+1\atop k}\right\}=k\left\{{n\atop k}\right\}+\left\{{n\atop k-1}\right\}$.
  Mathlib defines both families by exactly these recurrences, with the
  synopsis boundary values, so the recurrences themselves are present as
  definitions. The selected gap is the combinatorial statement: that the
  counts of permutations by number of cycles and of set partitions by number
  of blocks satisfy the recurrences, so that they coincide with Mathlib's
  numbers. Mathlib counts permutations of a given cycle type, and finite
  partitions of a finset form a finite type, but neither count is related to
  the Stirling numbers.

* **7.2. Connection with factorial powers.** For $n\in\mathbb N$,
  $x^{\overline n}=\sum_k\left[{n\atop k}\right]x^k$,
  $x^{\underline n}=\sum_ks(n,k)x^k$ with $s(n,k)=(-1)^{n-k}\left[{n\atop k}\right]$,
  $x^n=\sum_k\left\{{n\atop k}\right\}x^{\underline k}$ and
  $x^n=\sum_k(-1)^{n-k}\left\{{n\atop k}\right\}x^{\overline k}$. The third
  expansion is present: TauCeti proves it in every ring, and Mathlib at the
  natural numbers. The selected gap is the other three. A short argument: the
  recurrence $x^{\overline{n+1}}=x^{\overline n}(x+n)$ in the library, compared
  coefficientwise, gives the recurrence of 7.1 for the coefficients of
  $x^{\overline n}$, so they are $\left[{n\atop k}\right]$ by induction.
  Substituting $-x$ and using the library relation
  $(-x)^{\overline n}=(-1)^nx^{\underline n}$ gives the second expansion, and
  substituting $-x$ into the third expansion gives the fourth.

* **7.3. Orthogonality.** For all $n,m\ge0$,
  $\sum_k\left\{{n\atop k}\right\}s(k,m)=\delta_{nm}$ and
  $\sum_ks(n,k)\left\{{k\atop m}\right\}=\delta_{nm}$; equivalently, the
  matrices $(s(n,k))$ and $(\left\{{n\atop k}\right\})$ are mutually inverse.
  The libraries supply the expansion of powers in falling factorials and the
  monicity and degree of the falling factorials, but neither the signed
  numbers nor any inversion statement. A short argument, once the second
  expansion of 7.2 is available: substituting it into the third gives
  $x^n=\sum_m\bigl(\sum_k\left\{{n\atop k}\right\}s(k,m)\bigr)x^m$, and comparing
  coefficients gives the first relation. Substituting the third into the
  second and using that the falling factorials are linearly independent,
  being monic of distinct degrees, gives the second.

* **7.4. Explicit formula.** For $n,k\ge0$,
  $\left\{{n\atop k}\right\}=\frac1{k!}\sum_{j=0}^k(-1)^{k-j}\binom kjj^n$, with
  $0^0=1$, and $k!\left\{{n\atop k}\right\}$ is the number of surjections from
  $[n]$ onto $[k]$. TauCeti proves $\Delta^k[t\mapsto t^n](0)=k!\left\{{n\atop k}\right\}$
  in every ring, and Mathlib expands an iterated forward difference as the
  alternating binomial sum of shifted values. Mathlib also has
  inclusion–exclusion for unions of finite sets. A short argument: rewriting
  the TauCeti identity with Mathlib's expansion gives the formula. For the
  surjection count, the surjections that miss no point of $[k]$ are counted
  by inclusion–exclusion over the sets of maps that miss a given point, which
  gives the same alternating sum. Alternatively, each partition into $k$
  blocks yields $k!$ surjections by labelling its blocks, once the counting
  statement of 7.1 is available.

* **7.5. Generating functions.** Over a $\mathbb Q$-algebra, for $k\ge0$,
  $\sum_n\left\{{n\atop k}\right\}x^n/n!=(e^x-1)^k/k!$,
  $\sum_n\left[{n\atop k}\right]x^n/n!=\frac1{k!}\bigl(\log\frac1{1-x}\bigr)^k$, and
  $\sum_n\left\{{n\atop k}\right\}x^n=x^k/\bigl((1-x)(1-2x)\cdots(1-kx)\bigr)$. The
  bivariate forms are $\sum_{n,k}\left[{n\atop k}\right]y^kx^n/n!=(1-x)^{-y}$ and
  $\sum_{n,k}\left\{{n\atop k}\right\}y^kx^n/n!=\exp(y(e^x-1))$. The libraries supply
  formal $\exp$ and $\log(1+x)$, the identity $(e^x)^j=e^{jx}$, substitution
  of power series with its coefficient formula, and the coefficients of
  $(1-x)^{-d}$. TauCeti proves the generating function of the complete
  homogeneous symmetric polynomials, which at $(1,\ldots,k)$ is
  $\prod_{j\le k}(1-jx)^{-1}$. No generating function of Stirling numbers is
  stated. For the first identity, expanding $(e^x-1)^k$ binomially and
  applying $(e^x)^j=e^{jx}$ reduces it to the explicit formula 7.4. The
  logarithmic and bivariate forms require 7.2 together with the
  interpretation of $(1-x)^{-y}$ as $\exp(y\log\frac1{1-x})$, which the
  libraries do not supply as a series in two variables.

* **7.9. Eulerian numbers.** Let $\left\langle{n\atop k}\right\rangle$ be the
  number of permutations of $[n]$ with $k$ descents. Then Worpitzky's
  identity $x^n=\sum_k\left\langle{n\atop k}\right\rangle\binom{x+k}n$ holds,
  for $m\le n$, $m!\left\{{n\atop m}\right\}=\sum_k\left\langle{n\atop k}\right\rangle\binom k{n-m}$,
  and for $d\ge1$,
  $\sum_{m\ge0}m^dx^m=\sum_k\left\langle{d\atop k}\right\rangle x^{k+1}/(1-x)^{d+1}$.
  Neither library defines descents of a permutation or the Eulerian numbers.
  The libraries supply only permutations, binomial coefficient polynomials,
  and the series $(1-x)^{-d}$.

## 8. Bell numbers and Bell polynomials

Mathlib defines the Bell numbers by the recurrence
$\varpi_{n+1}=\sum_i\binom ni\varpi_{n-i}$ with $\varpi_0=1$. It defines the
refined counts of set partitions with prescribed block sizes by a closed
formula, and writes $\varpi_n$ as their sum over integer partitions; the
counting interpretation is left as a TODO. Mathlib proves the analytic Faà di
Bruno formula for iterated derivatives of composites of smooth functions,
summed over set partitions with ordered blocks. It has formal exponential and
logarithm series with substitution, and the moment- and cumulant-generating
functions of real random variables as analytic functions. TauCeti proves that
formal $\exp$ and $\log$ are inverse bijections, and gives the factorial-moment
series of the Poisson law. Item 8.1 is partly covered: the recurrence is
present, as the definition. Missing are the link between Bell and Stirling
numbers, the count of set partitions, the exponential generating function,
Dobiński's formula, Touchard, partial Bell and complete Bell polynomials, the
formal Faà di Bruno formula and the Bell-matrix homomorphism, the
moment–cumulant relations, and Touchard's congruence.

Sources: [mathematical synopsis](SYNOPSIS.md#8-bell-numbers-and-bell-polynomials); [coverage inventory](STRUCTURE.md#8-bell-numbers-and-bell-polynomials).

* **8.1. Bell numbers.** The Bell number
  $\varpi_n=\sum_k\left\{{n\atop k}\right\}$ is the number of set partitions of
  $[n]$. It satisfies $\varpi_{n+1}=\sum_{k=0}^n\binom nk\varpi_k$, has exponential
  generating function $\exp(e^x-1)$, and is given by Dobiński's formula
  $\varpi_n=e^{-1}\sum_{j\ge0}j^n/j!$, with $0^0=1$. Mathlib's Bell numbers are
  defined by this recurrence, so the recurrence is present as a definition.
  The selected gap is the rest: the identity
  $\varpi_n=\sum_k\left\{{n\atop k}\right\}$, the set-partition count, the
  generating function, and Dobiński's formula. TauCeti's Poisson
  factorial-moment series $\sum_je^{-1}j^{\underline k}/j!=1$, with the
  expansion of $j^n$ in falling factorials, gives
  $e^{-1}\sum_jj^n/j!=\sum_k\left\{{n\atop k}\right\}$. This is Dobiński's
  formula once the first identity is known.

* **8.3. Partial Bell polynomials.** For $n,k\ge0$, the partial Bell
  polynomial
  $B_{n,k}(x_1,x_2,\ldots)=\sum\frac{n!}{j_1!j_2!\cdots(1!)^{j_1}(2!)^{j_2}\cdots}x_1^{j_1}x_2^{j_2}\cdots$,
  summed over $j_1,j_2,\ldots\ge0$ with $\sum j_i=k$ and $\sum ij_i=n$, is the
  sum over the partitions of $[n]$ into $k$ blocks of $\prod_Bx_{|B|}$. It
  satisfies
  $\sum_{n\ge k}B_{n,k}t^n/n!=\frac1{k!}\bigl(\sum_{m\ge1}x_mt^m/m!\bigr)^k$, is
  homogeneous of degree $k$, and
  $B_{n,k}(abx_1,ab^2x_2,\ldots)=a^kb^nB_{n,k}(x_1,x_2,\ldots)$. Neither
  library defines partial Bell polynomials. Mathlib's closed count of set
  partitions with prescribed block sizes is the coefficient of the
  corresponding monomial, but it is not shown to count set partitions.
  Mathlib also supplies formal power series with substitution and
  multinomial coefficients.

* **8.5. Faà di Bruno formula.** Over a $\mathbb Q$-algebra, let
  $f=\sum_nf_nt^n/n!$ and $g=\sum_{m\ge1}g_mt^m/m!$. Then $h=f\circ g$ has
  coefficients $h_n=\sum_{k=0}^nf_kB_{n,k}(g_1,g_2,\ldots)$, and
  $B_{n,k}(h_1,h_2,\ldots)=\sum_jB_{n,j}(g_1,g_2,\ldots)B_{j,k}(f_1,f_2,\ldots)$, so
  that $B(f\circ g)=B(g)B(f)$ for the matrices $B(g)=[B_{n,k}(g)]_{n,k\ge1}$.
  Mathlib proves the analytic formula: the $n$-th derivative of a composite of
  $C^n$ functions over a nontrivially normed field is a sum over set
  partitions of $[n]$ with ordered blocks, of a derivative of the outer
  function times derivatives of the inner function. Mathlib also has the
  coefficient formula for substitution of formal power series. The
  formal-series formula in terms of partial Bell polynomials, and the
  multiplicativity of the Bell matrix, are absent. Both require 8.3.

* **8.6. Complete Bell polynomials and cumulants.** The complete Bell
  polynomials $Y_n=\sum_kB_{n,k}$ satisfy
  $\sum_{n\ge0}Y_n(x_1,\ldots,x_n)t^n/n!=\exp\bigl(\sum_{m\ge1}x_mt^m/m!\bigr)$ and
  $Y_{n+1}=\sum_{k=0}^n\binom nkx_{k+1}Y_{n-k}$. If a sequence of moments
  $(\mu_n)$ with $\mu_0=1$ has exponential generating function $\exp K(t)$,
  $K=\sum\kappa_mt^m/m!$, then $\mu_n=Y_n(\kappa_1,\ldots,\kappa_n)$, and
  conversely $\kappa_n=\sum_k(-1)^{k-1}(k-1)!\,B_{n,k}(\mu_1,\mu_2,\ldots)$ for
  $n\ge1$. TauCeti proves that formal $\exp$ and $\log$ are inverse
  bijections between series with constant term $0$ and series with constant
  term $1$, so $K$ exists and is unique. Mathlib identifies the moments of a
  real random variable with the derivatives at $0$ of its moment-generating
  function, and the first two derivatives of the cumulant-generating function
  with the mean and the variance. Complete Bell polynomials, higher cumulants
  and the moment–cumulant formulas are absent.

* **8.7. Touchard congruence.** For every prime $p$ and $n\ge0$,
  $\varpi_{n+p}\equiv\varpi_n+\varpi_{n+1}\pmod p$. The libraries supply only the
  Bell numbers and their recurrence; no congruence for Bell numbers or
  Stirling numbers is stated.

## 9. Lah numbers, rising and falling factorials

Mathlib has the rising and falling factorial polynomials, their recurrences,
their sign relation and the Vandermonde identity for falling factorials. It
also has the coefficients of $(1-x)^{-k}$ and the binomial series. TauCeti adds
the Chu–Vandermonde identity for rising factorials and the expansion of powers
in falling factorials. Neither library defines the Lah numbers or the factorial
powers with a general step, and no expansion of rising factorials in falling
factorials, or the reverse, is stated.

Sources: [mathematical synopsis](SYNOPSIS.md#9-lah-numbers-rising-and-falling-factorials); [coverage inventory](STRUCTURE.md#9-lah-numbers-rising-and-falling-factorials).

* **9.1. Lah numbers.** Let $L(n,k)$ be the number of partitions of $[n]$
  into $k$ nonempty blocks, each linearly ordered. For $n,k\ge1$,
  $L(n,k)=\binom{n-1}{k-1}\frac{n!}{k!}$, and
  $L(n+1,k)=(n+k)L(n,k)+L(n,k-1)$ for $n\ge0$, $k\ge1$. The libraries supply
  binomial coefficients and factorials but neither defines the Lah numbers
  or counts partitions into ordered blocks.

* **9.2. Connection between rising and falling factorials.** For
  $n\in\mathbb N$, $x^{\overline n}=\sum_kL(n,k)x^{\underline k}$ and
  $x^{\underline n}=\sum_k(-1)^{n-k}L(n,k)x^{\overline k}$. Hence the matrices
  $(L(n,k))$ and $((-1)^{n-k}L(n,k))$ are mutually inverse, so that
  $((-1)^nL(n,k))$ is an involution, and
  $L(n,k)=\sum_j\left[{n\atop j}\right]\left\{{j\atop k}\right\}$. The libraries
  supply the recurrences $x^{\overline{n+1}}=x^{\overline n}(x+n)$ and
  $x^{\underline{k+1}}=x^{\underline k}(x-k)$, and the relation
  $(-x)^{\overline n}=(-1)^nx^{\underline n}$. A short argument, given the
  recurrence of 9.1: since $(x+n)x^{\underline k}=x^{\underline{k+1}}+(n+k)x^{\underline k}$,
  multiplying the first expansion for $n$ by $x+n$ reproduces the Lah
  recurrence, so the first expansion follows by induction. Substituting $-x$
  gives the second. Composing the two expansions and using linear
  independence of the falling factorials gives the inverse relation, and
  substituting 7.2 into $x^{\overline n}=\sum_j\left[{n\atop j}\right]x^j$
  gives the Stirling product formula.

## 10. Integer partitions

Mathlib supplies partitions with restricted parts and restricted multiplicities, a general product formula for weighted partition generating functions, Glaisher's theorem with Euler's odd–distinct theorem, the pentagonal number theorem for formal power series over any commutative ring and for the analytic Euler function, conjugation of partitions as an involution, and the count of compositions. TauCeti adds the parts of the conjugate as column lengths and symmetric quantum binomial coefficients with Cauchy's binomial theorem at $q^2$. Item 10.2 is covered. Items 10.1, 10.3 and 10.10 are partly covered: the product formulas for partitions with parts in a set and for distinct parts, the pentagonal product identity, and the total count of compositions are present. Missing are the $q$-Pochhammer symbol and the Gaussian binomial coefficients in their standard normalization, the $q$-binomial theorem and Euler's identities, the Jacobi triple product, the Rogers–Ramanujan identities, the divisor-sum recurrence, self-conjugate partitions and the Durfee-square identity, the pentagonal recurrence for $p(n)$, the conjugation identity for partitions with at most $m$ parts, and the count of compositions with $k$ parts.

Sources: [mathematical synopsis](SYNOPSIS.md#10-integer-partitions); [coverage inventory](STRUCTURE.md#10-integer-partitions).

* **10.4. Jacobi triple product.** As formal series in $q$ with coefficients
  Laurent polynomials in $z$,
  $$\prod_{n\ge1}(1-q^{2n})(1+zq^{2n-1})(1+z^{-1}q^{2n-1})=\sum_{n\in\mathbb Z}z^nq^{n^2}.$$
  Mathlib defines the two-variable Jacobi theta function analytically as a
  bilateral series and proves the pentagonal number theorem for formal power
  series, which the triple product implies; no product formula for a theta
  series, formal or analytic, is proved, and neither library sets up series
  in $q$ over the Laurent polynomials in $z$ for this purpose.

* **10.5. Gaussian binomial coefficients.** For $0\le k\le n$,
  $\binom nk_q=(q;q)_n/\bigl((q;q)_k(q;q)_{n-k}\bigr)$ is a polynomial in $q$
  with nonnegative integer coefficients, equal to $\sum_\lambda q^{|\lambda|}$
  over the partitions $\lambda$ fitting in a $k\times(n-k)$ rectangle. It
  satisfies $\binom nk_q=\binom{n-1}{k-1}_q+q^k\binom{n-1}k_q$ and
  $\prod_{i=0}^{n-1}(1+q^it)=\sum_{k=0}^nq^{k(k-1)/2}\binom nk_qt^k$.
  TauCeti has the symmetric quantum binomial coefficients over a field and
  in $\mathbb Z[v,v^{-1}]$, with their two Pascal rules, the factorial formula
  and Cauchy's binomial theorem for $\prod_j(1+q^{2j}X)$. The standard
  coefficient in the variable $q^2$ is $q^{k(n-k)}$ times the symmetric one,
  so these are ingredients in another normalization. The definition in
  $\mathbb Z[q]$, nonnegativity, the partition interpretation and the
  statements in the normalization of the synopsis are absent.

* **10.6. $q$-binomial theorem and Euler's identities.** As formal series in
  $z$ and $q$,
  $$\sum_{n\ge0}\frac{(a;q)_n}{(q;q)_n}z^n=\frac{(az;q)_\infty}{(z;q)_\infty},\qquad
  \sum_{n\ge0}\frac{z^n}{(q;q)_n}=\frac1{(z;q)_\infty},\qquad
  \sum_{n\ge0}\frac{q^{n(n-1)/2}z^n}{(q;q)_n}=(-z;q)_\infty.$$
  Neither library defines the $q$-Pochhammer symbol or states any of these
  identities. Mathlib's coefficientwise convergence of infinite products of
  power series, used for the partition products, is the setting in which
  they would be stated.

* **10.7. Rogers–Ramanujan identities.**
  $$\sum_{n\ge0}\frac{q^{n^2}}{(q;q)_n}=\prod_{n\ge0}\frac1{(1-q^{5n+1})(1-q^{5n+4})},\qquad
  \sum_{n\ge0}\frac{q^{n^2+n}}{(q;q)_n}=\prod_{n\ge0}\frac1{(1-q^{5n+2})(1-q^{5n+3})}.$$
  Equivalently, the partitions of $n$ into parts differing by at least $2$ are
  equinumerous with the partitions of $n$ into parts congruent to $\pm1$
  modulo $5$, and those in which in addition every part is at least $2$ with
  the partitions into parts congruent to $\pm2$ modulo $5$. Mathlib supplies
  the product side as a restricted-parts generating function; nothing else is
  present.

* **10.8. Divisor sums.** With $\sigma(k)$ the sum of the divisors of $k$,
  $np(n)=\sum_{k=1}^n\sigma(k)\,p(n-k)$ for $n\ge1$; this is the logarithmic
  derivative of $\prod_{k\ge1}(1-q^k)^{-1}$. Mathlib supplies the partition
  product, the formal derivative of power series, the divisor-sum function,
  and an analytic Lambert-series identity for $\sum n^kr^n/(1-r^n)$; the
  recurrence is not stated. A short argument: with $P=\sum p(n)q^n$, the
  pentagonal product $E=\prod(1-q^k)$ satisfies $PE=1$, and
  $qE'/E=-\sum_k kq^k/(1-q^k)=-\sum_n\sigma(n)q^n$ is computed on finite
  products and passed to the limit coefficientwise; then
  $qP'=-PqE'/E=P\sum_n\sigma(n)q^n$, whose coefficient of $q^n$ is the
  recurrence.

* **10.9. Self-conjugate partitions and Durfee squares.** The number of
  self-conjugate partitions of $n$ equals the number of partitions of $n$ into
  distinct odd parts, with generating function $\prod_{i\ge1}(1+q^{2i-1})$.
  Classifying partitions by the side of their Durfee square gives
  $1/(q;q)_\infty=\sum_{k\ge0}q^{k^2}/(q;q)_k^2$. Mathlib defines conjugation
  and the partitions into distinct odd parts, and TauCeti identifies the parts
  of the conjugate with the column lengths; self-conjugacy, hooks, Durfee
  squares and both identities are absent.

## 11. Finite operator calculus, Appell and Sheffer sequences

Mathlib supplies the shift $p(x)\mapsto p(x+a)$ on polynomials with its commutation with the derivative, Hasse derivatives and Taylor's formula, forward differences of functions with the Gregory–Newton formula, polynomial sequences and their bases, the falling and rising factorials with the Chu–Vandermonde identity, Stirling numbers with $x^n=\sum_kS(n,k)x^{\underline k}$, the Bernoulli polynomials with their derivative and generating function, the probabilists' Hermite polynomials, and substitution and compositional inversion of formal power series. TauCeti adds Boole's formula $E^a=e^{aD}$ over $\mathbb Q$-algebras, the difference rule for falling factorials, the derivative and analytic generating function of the Hermite polynomials, and the group of formal coordinates under composition. Items 11.1, 11.2, 11.3, 11.4, 11.7, 11.8 and 11.10 are partly covered. Present are $E^a=e^{aD}$, the basic-sequence pairs $D\leftrightarrow x^n$ and $\Delta\leftrightarrow x^{\underline n}$, the binomial-type identities for $x^n$ and $x^{\underline n}$, the expansion theorem for shifts expanded in $D$ or $\Delta$, the Appell properties of the Bernoulli and Hermite polynomials, the second-kind Stirling expansion, and the Bernoulli recurrence and binomial form. Missing is the finite operator calculus itself: the isomorphism between shift-invariant operators and $K[[t]]$, basic sequences of delta operators, the characterization and generating function of sequences of binomial type, the expansion theorem, the transfer formulas, Sheffer and Appell sequences in general, connection constants, the Abel identities, the Euler polynomials, and umbral composition.

Sources: [mathematical synopsis](SYNOPSIS.md#11-finite-operator-calculus-appell-and-sheffer-sequences); [coverage inventory](STRUCTURE.md#11-finite-operator-calculus-appell-and-sheffer-sequences).

* **11.1. Shift-invariant operators.** Let $K$ be a field of characteristic
  $0$, operators act on $K[x]$, $D$ is the derivative and $E^a$ the shift
  $p(x)\mapsto p(x+a)$. Call a linear operator $T$ shift-invariant if
  $TE^a=E^aT$ for all $a\in K$. Every shift-invariant operator is $T=f(D)$
  for a unique $f\in K[[t]]$, namely $f(t)=\sum_k(Tx^k)(0)\,t^k/k!$, and
  $T\mapsto f$ is an algebra isomorphism from the shift-invariant operators
  onto $K[[t]]$. In particular $E^a=e^{aD}$ and $\Delta=E^1-I=e^D-1$.
  The libraries prove that $D$ commutes with every shift and, in TauCeti,
  that $E^a=e^{aD}$ over a commutative $\mathbb Q$-algebra. No action of
  $K[[t]]$ on $K[x]$ through $D$ is defined, and the representation theorem
  and the isomorphism are absent.

* **11.2. Delta operators and basic sequences.** Let $K$, $D$ and $E^a$ be
  as in 11.1, and let a polynomial sequence be a sequence $(p_n)_{n\ge0}$
  with $\deg p_n=n$. A delta operator is a shift-invariant $Q$ with $Qx$ a
  nonzero constant; equivalently $Q=f(D)$ with $f(0)=0$ and $f'(0)\ne0$.
  Each delta operator has a unique basic sequence: a polynomial sequence
  with $p_0=1$, $p_n(0)=0$ for $n\ge1$, and $Qp_n=np_{n-1}$. Examples are
  $D\leftrightarrow x^n$, $\Delta\leftrightarrow x^{\underline n}$,
  $I-E^{-1}\leftrightarrow x^{\overline n}$,
  $DE^a\leftrightarrow x(x-an)^{n-1}$ and $\log(I+D)\leftrightarrow T_n(x)$
  (Touchard). The libraries supply the pair $D\leftrightarrow x^n$ and,
  through TauCeti's difference rule for falling factorials, the pair
  $\Delta\leftrightarrow x^{\underline n}$ on polynomial functions. A shifted
  form of the rising pair is present in Mathlib. Delta operators, existence
  and uniqueness of basic sequences, the characterization through $f$, and
  the Abel and Touchard pairs are absent.

* **11.3. Sequences of binomial type.** Let $K$ be a field of characteristic
  $0$. A polynomial sequence is of binomial type if
  $p_n(x+y)=\sum_k\binom nkp_k(x)p_{n-k}(y)$ for all $n$. It is of binomial
  type if and only if it is the basic sequence of a delta operator $Q=f(D)$,
  and then $\sum_{n\ge0}p_n(x)t^n/n!=\exp(x\,\bar f(t))$ with $\bar f$ the
  compositional inverse of $f$. Mathlib proves the binomial theorem and the
  Chu–Vandermonde identity $(r+s)^{\underline k}=\sum\binom kir^{\underline i}s^{\underline{k-i}}$,
  which are the binomial-type identities for $x^n$ and $x^{\underline n}$,
  and it has the compositional inverse. The characterization and the
  generating function are absent.

* **11.4. Expansion theorem.** Let $K$ be a field of characteristic $0$ and
  $Q$ a delta operator on $K[x]$ with basic sequence $(p_n)$. Every
  shift-invariant operator is $T=\sum_{k\ge0}\frac{(Tp_k)(0)}{k!}Q^k$. Two
  special cases are present. TauCeti's Boole formula gives
  $E^a=\sum_ka^kD^k/k!$, and Mathlib's Gregory–Newton formula gives
  $E^n=\sum_k\binom nk\Delta^k$ for $n\in\mathbb N$ on functions. The general
  theorem, which needs 11.1 and 11.2, is absent.

* **11.5. Transfer formula.** Let $K$ be a field of characteristic $0$ and
  $Q=DP$ with $P$ an invertible shift-invariant operator on $K[x]$. Then the
  basic sequence of $Q$ is $p_0=1$ and $p_n(x)=xP^{-n}x^{n-1}=Q'P^{-n-1}x^n$
  for $n\ge1$, where $T'=Tx-xT$ is the Pincherle derivative. It also satisfies
  $p_{n+1}=x(Q')^{-1}p_n$. The libraries supply only the derivative,
  polynomial sequences and compositional inversion of series. They define
  neither the Pincherle derivative nor any of these closed forms.

* **11.6. Sheffer sequences.** Let $K$ be a field of characteristic $0$ and
  $Q=f(D)$ a delta operator on $K[x]$ with basic sequence $(p_n)$. A
  polynomial sequence $(s_n)$ is a Sheffer sequence for $Q$ if
  $\sum_{n\ge0}s_n(x)t^n/n!=A(t)\exp(x\,\bar f(t))$ for some $A\in K[[t]]$
  with $A(0)\ne0$. Equivalently $s_n=S^{-1}p_n$ for an invertible
  shift-invariant $S=s(D)$, and then $A(t)=1/s(\bar f(t))$. A polynomial
  sequence with $Qs_n=ns_{n-1}$ for all $n\ge1$ is a Sheffer sequence for
  $Q$. Sheffer sequences satisfy $s_n(x+y)=\sum_k\binom nks_k(x)p_{n-k}(y)$.
  The libraries contain only the series operations and particular sequences.
  Sheffer sequences, their generating functions and the Sheffer identity are
  absent.

* **11.7. Appell sequences.** Let $K$ be a field of characteristic $0$. A
  polynomial sequence with $s_n'=ns_{n-1}$ for all $n\ge1$ is an Appell
  sequence; these are the Sheffer sequences for $D$. Equivalently
  $\sum s_n(x)t^n/n!=A(t)e^{xt}$ with $A(0)\ne0$, or
  $s_n(x)=\sum_k\binom nks_k(0)x^{n-k}$ for all $n$. Under umbral
  composition the Appell sequences form a group isomorphic to the
  multiplicative group of series with nonzero constant term. The Bernoulli
  polynomials, the Euler polynomials and the probabilists' Hermite
  polynomials $\mathit{He}_n$ are Appell sequences with $A(t)=t/(e^t-1)$,
  $2/(e^t+1)$ and $e^{-t^2/2}$. Present are the Bernoulli case in Mathlib,
  with the derivative rule, the binomial form and the generating function in
  multiplied-out form, and in TauCeti the derivative rule for $\mathit{He}_n$
  and the generating function $\exp(xt-t^2/2)$ as a convergent series over
  $\mathbb C$ and $\mathbb R$. Missing are the equivalence of the three
  characterizations, the group isomorphism, the formal Hermite generating
  function, and the Euler polynomials, which neither library defines.

* **11.8. Connection constants.** Let $K$ be a field of characteristic $0$
  and $(p_n)$, $(q_n)$ sequences of binomial type with delta operators
  $f(D)$ and $h(D)$. Then $p_n(x)=\sum_kc_{n,k}q_k(x)$ with
  $\sum_{n\ge k}c_{n,k}t^n/n!=\frac1{k!}\bigl(h(\bar f(t))\bigr)^k$. The
  Stirling numbers of both kinds and the Lah numbers arise in this way from
  the pairs among $x^n$, $x^{\underline n}$ and $x^{\overline n}$. The
  libraries prove the second-kind expansion
  $x^n=\sum_kS(n,k)x^{\underline k}$, in Mathlib on $\mathbb N$ and in TauCeti
  in any ring. The general formula, the expansion of $x^{\underline n}$
  through Stirling numbers of the first kind, and the Lah numbers are absent.

* **11.9. Abel identities.** Over a field $K$ of characteristic $0$, the Abel
  polynomials $A_n(x;z)=x(x-zn)^{n-1}$, with $A_0=1$, are the basic sequence
  of $DE^z$ and are of binomial type:
  $(x+y)(x+y-zn)^{n-1}=\sum_k\binom nkx(x-zk)^{k-1}y(y-z(n-k))^{n-k-1}$.
  Abel's identity $(x+y)^n=\sum_k\binom nkx(x-kz)^{k-1}(y+kz)^{n-k}$, with
  $y^n$ as the term $k=0$, is the Sheffer identity of 11.6 for the Sheffer
  sequence $(x-nz)^n$ of $DE^z$, with $y$ replaced by $y+nz$. Neither
  library states the Abel polynomials or either identity. The binomial
  theorem and the shift operator are the only ingredients present. The
  identity is selected as the principal concrete identity of the section, and
  it can also be proved independently of the operator calculus.

* **11.11. Umbral composition.** Over a field $K$ of characteristic $0$, the
  umbral composition of polynomial sequences $r_n(x)=\sum_ka_{n,k}x^k$ and
  $(s_n)$ is $r_n(\mathbf s)=\sum_ka_{n,k}s_k(x)$. If $(r_n)$ has exponential
  generating function $g(t)e^{xf(t)}$ and $(s_n)$ has $h(t)e^{xl(t)}$, then
  $(r_n(\mathbf s))$ has $g(t)\,h(f(t))\,e^{xl(f(t))}$. Sheffer sequences form
  a group under umbral composition, and sequences of binomial type form a
  subgroup. Mathlib supplies substitution of power series with its
  associativity, and TauCeti supplies the group of series $ut+\cdots$ under
  composition, which is the group underlying the binomial-type subgroup.
  Umbral composition, its generating-function law and both groups of
  sequences are absent.

## 12. Riordan arrays

Mathlib supplies substitution of formal power series, with the coefficient formula $[t^n]A(h)=\sum_ka_k[t^n]h^k$, associativity of composition, and the unique compositional inverse of a series with zero constant term and unit linear coefficient. It also has the series $(1-t)^{-(d+1)}$ and the Catalan series. TauCeti packages the invertible series under composition as a group and proves the ballot formula for non-crossing half-diagrams. Item 12.1 is partly covered: its fundamental identity is present in the case $d=1$. Riordan arrays themselves, infinite lower-triangular matrices and their products, the Riordan group, the $A$- and $Z$-sequences, the standard examples as arrays, the exponential Riordan group with its Sheffer correspondence, and Lagrange inversion are missing.

Sources: [mathematical synopsis](SYNOPSIS.md#12-riordan-arrays); [coverage inventory](STRUCTURE.md#12-riordan-arrays).

* **12.1. Riordan arrays.** Let $K$ be a commutative ring and
  $d,h\in K[[t]]$ with $d(0)$ a unit, $h(0)=0$ and $h'(0)$ a unit. The
  Riordan array $(d,h)$ is the infinite lower triangular matrix with entries
  $d_{n,k}=[t^n]\,d(t)h(t)^k$. For every sequence $(a_k)$ with generating
  function $A$, $\sum_kd_{n,k}a_k=[t^n]\,d(t)A(h(t))$. Mathlib's coefficient
  formula for substitution is this identity for $d=1$. The arrays are not
  defined. A short argument: since $h(0)=0$, $d_{n,k}=0$ for $k>n$, so the
  sum is finite. Write $[t^n]\,d\,A(h)=\sum_{j\le n}[t^j]d\cdot[t^{n-j}]A(h)$,
  expand $[t^{n-j}]A(h)=\sum_ka_k[t^{n-j}]h^k$ by the substitution formula,
  and exchange the two finite sums to obtain
  $\sum_ka_k[t^n]\,d\,h^k$. The statement is selected because the rest of the
  section rests on it.

* **12.2. Riordan group.** In the setting of 12.1, Riordan arrays form a
  group under matrix multiplication, with
  $(d,h)(e,g)=(d\cdot(e\circ h),\,g\circ h)$, identity $(1,t)$, and
  $(d,h)^{-1}=(1/(d\circ\bar h),\,\bar h)$. The arrays $(d,t)$ form the
  Appell subgroup, isomorphic to the multiplicative group of the series $d$
  with $d(0)$ a unit; the arrays $(1,h)$ form the Lagrange subgroup. Since
  $(1,h)(1,g)=(1,g\circ h)$, the map $h\mapsto(1,\bar h)$ is an isomorphism
  from the composition group onto the Lagrange subgroup. The libraries
  supply associativity of substitution, the compositional inverse, and
  TauCeti's group of series under composition. Neither library has the matrix
  product or the group of pairs. A short argument, given 12.1 and a
  product of lower-triangular $\mathbb N\times\mathbb N$ matrices by finite
  sums: column $k$ of $(e,g)$ has generating function $e\,g^k$. Applying the
  fundamental theorem of 12.1 to that column gives the entries
  $[t^n]\,d\,(e\circ h)(g\circ h)^k$ of the product. Associativity and the
  identity then follow from those of substitution. The inverse formula
  follows from the product law and the two-sided compositional inverse. The
  subgroup statements are the restrictions of the product law to $h=t$ and to
  $d=1$.

* **12.3. A- and Z-sequences.** Over a nontrivial commutative ring $K$, a lower
  triangular matrix with invertible diagonal is a Riordan array if and only
  if there is a sequence $(a_j)$ with $a_0\ne0$ such that
  $d_{n+1,k+1}=\sum_{j\ge0}a_jd_{n,k+j}$ for all $n,k\ge0$. Such an array also
  has a unique sequence $(z_j)$ with $d_{n+1,0}=\sum_{j\ge0}z_jd_{n,j}$. With
  $A=\sum a_jt^j$ and $Z=\sum z_jt^j$, $h=tA(h)$ and $d=d(0)/(1-tZ(h))$.
  Neither library has anything on this characterization. The relation
  $h=tA(h)$ links it to the Lagrange equation of section 3.

* **12.5. Exponential Riordan arrays.** Let $K$ be a $\mathbb Q$-algebra
  (a field of characteristic $0$ for the Sheffer correspondence, as in
  section 11) and $g,f\in K[[t]]$ with $g(0)$ a unit, $f(0)=0$ and $f'(0)$
  a unit. The exponential Riordan array $[g,f]$ has entries
  $n!\,[t^n]\,g(t)f(t)^k/k!$. These arrays form a group under multiplication
  with the law of 12.2. Pascal's triangle is $[e^t,t]$, the Stirling arrays
  are $[1,e^t-1]$ and $[1,\log(1-t)^{-1}]$, and the Lah array is
  $[1,t/(1-t)]$. The row polynomials $s_n(x)=\sum_kd_{n,k}x^k$ of $[g,f]$
  form the Sheffer sequence for the delta operator $\bar f(D)$ with
  $\sum s_n(x)t^n/n!=g(t)e^{xf(t)}$, and this correspondence is an
  isomorphism between the exponential Riordan group and the group of
  Sheffer sequences under umbral composition. The libraries supply the
  exponential and logarithmic series and the Stirling numbers, whose
  exponential generating functions belong to section 7. The arrays, their
  group, and the Sheffer correspondence, which depends on 11.6 and 11.11,
  are absent.

## 13. Bernoulli numbers and polynomials

Mathlib defines the Bernoulli numbers in both sign conventions and the Bernoulli polynomials over $\mathbb Q$. It proves their exponential generating functions over any $\mathbb Q$-algebra, the recurrence and odd vanishing, the derivative, difference and reflection identities, Faulhaber's formula, the multiplication theorem, the midpoint values, the theorem of von Staudt and Clausen, the Fourier series for $n\ge2$, and the values $\zeta(2n)$ and $\zeta(1-2n)$. TauCeti adds the quotient-free generating function $B(X)e^{tX}$ and the Euler–Maclaurin formula of every order with exact remainder. Items 13.1, 13.3, 13.4, 13.5 and 13.9 are covered. Items 13.2, 13.8, 13.10 and 13.11 are partly covered: the Appell expansion, derivative and mean value; the two zeta formulas; the Fourier series for $n\ge2$; and the Euler–Maclaurin formula are present. Their missing parts (the addition formula and the integral over $[x,x+1]$, the sign of $B_{2n}$, the sawtooth series for $n=1$, and the vanishing remainder for polynomials) are short corollaries, or in the case of the sawtooth series a Fourier-analytic statement outside the algebraic core, and are not selected. Missing are the expression of $B_n$ through Stirling numbers of the second kind and the higher-order Bernoulli polynomials.

Sources: [mathematical synopsis](SYNOPSIS.md#13-bernoulli-numbers-and-polynomials); [coverage inventory](STRUCTURE.md#13-bernoulli-numbers-and-polynomials).

* **13.6. Stirling numbers.** For $n\ge0$,
  $B_n=\sum_{k=0}^n\frac{(-1)^kk!}{k+1}\left\{{n\atop k}\right\}$, where
  $\left\{{n\atop k}\right\}$ is the number of partitions of $[n]$ into $k$
  nonempty blocks and $B_1=-\tfrac12$. Mathlib supplies the Bernoulli numbers with their
  generating function, the Stirling numbers of the second kind, and the expansion of
  $x^n$ in falling factorials; no statement links Bernoulli and Stirling numbers. A short
  argument: by the exponential generating function of the Stirling numbers (section 7),
  $\sum_n\bigl(\sum_k\frac{(-1)^kk!}{k+1}\left\{{n\atop k}\right\}\bigr)\frac{t^n}{n!}
  =\sum_k\frac{(-1)^k(e^t-1)^k}{k+1}$, which is $\log(1+u)/u$ at $u=e^t-1$, that is
  $t/(e^t-1)$. Comparing with Mathlib's generating function of `bernoulli` gives the identity.
  Equivalently, apply the operator identity $D/(e^D-1)=\log(1+\Delta)/\Delta$ to $x^n$ at
  $0$ and use $\Delta^kx^n|_{x=0}=k!\left\{{n\atop k}\right\}$.

* **13.7. Higher-order Bernoulli polynomials.** Let $K$ be a $\mathbb Q$-algebra and
  $a\in K$. Define $B_n^{(a)}(x)$ by
  $\bigl(t/(e^t-1)\bigr)^ae^{xt}=\sum_nB_n^{(a)}(x)t^n/n!$, where the power is taken by the
  binomial series of a series with constant term $1$. Then
  $B_n^{(a+b)}(x+y)=\sum_k\binom nkB_k^{(a)}(x)B_{n-k}^{(b)}(y)$, and
  $B_n^{(n+1)}(x)=(x-1)(x-2)\cdots(x-n)$. The libraries supply the exponential series, the
  Bernoulli series $t/(e^t-1)$, rescaling, and the formal binomial series; higher-order
  Bernoulli polynomials are not defined. The addition formula is a direct consequence of
  $F^aF^b=F^{a+b}$ and $e^{xt}e^{yt}=e^{(x+y)t}$ once complex powers of series with constant
  term $1$ are available. The closed form of $B_n^{(n+1)}$ needs a further argument, for
  example by Lagrange inversion or by comparing
  $\frac{d}{dt}$ of $(t/(e^t-1))^{n+1}e^{xt}$ with a falling-factorial generating function.

## 14. Euler numbers and polynomials

Neither library defines the Euler numbers or polynomials, the secant and tangent numbers, or alternating permutations. The only results present are Mathlib's Leibniz series $\beta(1)=\pi/4$ and the value $\beta(3)=\pi^3/32$, so item 14.7 is partly covered. Mathlib's Bernoulli polynomial theory (generating function, multiplication theorem, Fourier series) and the exponential, sine and cosine power series supply ingredients, and TauCeti's $L$-value formulas for Dirichlet characters express $\beta(2n+1)$ through generalized Bernoulli numbers. Items 14.3 and 14.5 are not selected: the alternating power sums follow by telescoping from the difference equation of 14.2, and the multiplication theorem for odd $m$ follows from the generating function of 14.1 by summing a geometric progression in $e^{t/m}$.

Sources: [mathematical synopsis](SYNOPSIS.md#14-euler-numbers-and-polynomials); [coverage inventory](STRUCTURE.md#14-euler-numbers-and-polynomials).

* **14.1. Definition.** The Euler polynomials $E_n(x)$ and Euler numbers $E_n$ are defined by
  $\frac{2e^{xt}}{e^t+1}=\sum_nE_n(x)\frac{t^n}{n!}$ and
  $\mathop{\mathrm{sech}}t=\sum_nE_n\frac{t^n}{n!}$, so that $E_n=2^nE_n(\tfrac12)$. Then
  $E_0=1$, $E_2=-1$, $E_4=5$, $E_{2n+1}=0$, and every $E_n$ is an integer. Neither library
  defines these objects; Mathlib supplies the exponential series, rescaling and inversion of
  power series with invertible constant term. Integrality needs an argument, for instance
  from the recurrence $\sum_{k}\binom{2n}{2k}E_{2k}=0$ for $n\ge1$, which follows from
  $\cosh t\cdot\mathop{\mathrm{sech}}t=1$.

* **14.2. Appell property, difference equation and symmetry.** For $n\ge1$,
  $E_n'(x)=nE_{n-1}(x)$. For all $n$, $E_n(x+1)+E_n(x)=2x^n$ and
  $E_n(1-x)=(-1)^nE_n(x)$, and
  $E_n(x)=\sum_k\binom nk\frac{E_k}{2^k}(x-\tfrac12)^{n-k}$. The libraries supply only the
  power-series tools. Each identity is a coefficient comparison in the generating function of
  14.1, as for the corresponding Bernoulli identities in Mathlib; together they organize the
  theory of Euler polynomials and are needed for 14.3–14.5.

* **14.4. Relation to Bernoulli polynomials.** For $n\ge1$,
  $E_{n-1}(x)=\frac{2^n}n\bigl(B_n(\tfrac{x+1}2)-B_n(\tfrac x2)\bigr)$ and
  $E_{n-1}(0)=-\frac{2(2^n-1)}nB_n$. Mathlib supplies the Bernoulli polynomials, their
  generating function and their difference equation; Euler polynomials are absent. A short
  argument: from $\frac2{e^t+1}=\frac2{e^t-1}-\frac4{e^{2t}-1}$, the generating function of
  14.1 is a combination of two Bernoulli generating functions in $2t$ evaluated at $x/2$ and
  $(x+1)/2$; comparing coefficients gives the first identity, and $x=0$ with the midpoint value
  $B_n(\tfrac12)=-(1-2^{1-n})B_n$ (Mathlib) gives the second.

* **14.6. Alternating permutations.** Let $A_n$ be the number of permutations $w$ of $[n]$
  with $w_1>w_2<w_3>\cdots$ ($A_0=A_1=1$). Then
  $\sum_nA_nx^n/n!=\sec x+\tan x$. Hence $A_{2n}=(-1)^nE_{2n}$, and
  $A_{2n-1}=(-1)^{n-1}2^{2n}(2^{2n}-1)B_{2n}/(2n)$ for $n\ge1$. Mathlib supplies
  permutations and the sine and cosine power series; alternating permutations, $\sec$ and
  $\tan$ as power series, and André's theorem are absent. The standard proof establishes the
  recurrence $2A_{n+1}=\sum_k\binom nkA_kA_{n-k}$ ($n\ge1$) by removing the largest entry,
  turns it into the differential equation $2y'=1+y^2$, and solves it; the expressions through
  $E_{2n}$ and $B_{2n}$ then follow from 14.1 and from the Bernoulli expansion of
  $\tan x$.

* **14.7. Dirichlet beta values.** For $n\ge0$,
  $\sum_{k\ge0}\frac{(-1)^k}{(2k+1)^{2n+1}}=\frac{(-1)^nE_{2n}\pi^{2n+1}}{4^{n+1}(2n)!}$,
  the series converging conditionally for $n=0$ and absolutely otherwise. The cases $n=0$
  (Leibniz) and $n=1$ ($\pi^3/32$) are present in Mathlib. Mathlib's sine series of the
  Bernoulli polynomials at $x=\tfrac14$ expresses the left side for $n\ge1$ through
  $B_{2n+1}(\tfrac14)$, and TauCeti expresses it through a generalized Bernoulli number.
  The selected gap is the general formula: with 14.4, $B_{2n+1}(\tfrac14)$ is a rational
  multiple of $E_{2n}$, which together with Mathlib's sine series gives the formula for
  $n\ge1$.

## 15. Catalan numbers and tree series

Mathlib supplies the Catalan numbers with their convolution recurrence and $(n+1)C_n=\binom{2n}n$, the Catalan series over $\mathbb N$ with $C=1+xC^2$, and the Catalan counts of binary trees and Dyck words. TauCeti adds the Catalan count of noncrossing partitions and pairings, the Narayana count of noncrossing partitions by blocks, the weak ballot formula for half-diagrams, the integral square root $1+2XC(-X)$ of $1+4X$, the functional equation $M=C(zM)$ for noncrossing partitions weighted by block sizes, contour walks of trees, and the hook-length formula. Items 15.1 and 15.2 are partly covered: the recurrences, the central-binomial formula and the quadratic equation, and the families of Dyck paths, binary trees, ballot sequences and noncrossing partitions are present. Missing are the remaining Catalan families, the ballot theorem with positive partial sums, Narayana numbers for Dyck paths, Fuss–Catalan numbers and Lagrange inversion for trees, plane trees, all enumeration of labelled trees and forests with the tree function, and the Pólya–Otter equations for unlabelled trees.

Sources: [mathematical synopsis](SYNOPSIS.md#15-catalan-numbers-and-tree-series); [coverage inventory](STRUCTURE.md#15-catalan-numbers-and-tree-series).

* **15.2. Catalan families.** For $n\ge0$, $C_n$ counts Dyck paths of length
  $2n$; binary trees with $n$ internal vertices; plane trees with $n+1$
  vertices; triangulations of a convex $(n+2)$-gon; noncrossing partitions of
  $[n]$; permutations of $[n]$ avoiding the pattern $231$; ballot sequences of
  $n$ terms $+1$ and $n$ terms $-1$ with nonnegative partial sums; and standard
  Young tableaux of shape $(n,n)$. Dyck paths, binary trees and ballot
  sequences (as Dyck words) are counted in Mathlib, and noncrossing partitions
  of $[n]$ in TauCeti. The selected gap is the remaining four families: plane
  trees, triangulations and $231$-avoiding permutations are not defined in
  either library. For the tableaux, a short argument: the hook lengths of the
  $2\times n$ rectangle are $n+1,\ldots,2$ in the first row and $n,\ldots,1$
  in the second, so TauCeti's multiplicative hook-length formula gives
  $f^{(n,n)}\,(n+1)!\,n!=(2n)!$, hence $f^{(n,n)}=C_n$ by Mathlib's
  $(n+1)C_n=\binom{2n}n$.

* **15.3. Ballot numbers and Narayana numbers.** For $a>b\ge0$, the number
  of sequences of $a$ terms $+1$ and $b$ terms $-1$ with all partial sums
  positive is $\frac{a-b}{a+b}\binom{a+b}a$. For $n\ge1$ and $1\le k\le n$,
  the Narayana numbers $N(n,k)=\frac1n\binom nk\binom n{k-1}$ count Dyck paths
  of length $2n$ with $k$ peaks, and $\sum_{k=1}^nN(n,k)=C_n$. TauCeti counts
  half-diagrams, equivalently paths with nonnegative partial sums ending at a
  given height, by a difference of binomial coefficients, and counts
  noncrossing partitions of $[n]$ with $k$ blocks by $N(n,k)$; Mathlib has
  Dyck words. The ballot theorem with positive partial sums, the peak
  statistic on Dyck paths, and the summation identity are not stated.

* **15.4. Fuss–Catalan numbers.** For $s\ge1$ let $C_s(x)$ be the series
  with $C_s=1+xC_s^s$. Then $[x^0]C_s(x)^r=1$ and, for real $r$ and $n\ge1$,
  $[x^n]C_s(x)^r=\frac rn\binom{sn+r-1}{n-1}$, a polynomial in $r$; when
  $sn+r\ne0$ this equals $\frac r{sn+r}\binom{sn+r}n$. The number of $s$-ary
  trees with $n$ internal vertices is $\frac1{(s-1)n+1}\binom{sn}n$. Only the
  case $s=2$, $r=1$ is present, through the Catalan series and the binary
  tree count of Mathlib; neither library has Lagrange inversion, the series
  $C_s$, its powers, or $s$-ary trees.

* **15.5. Plane trees and Lagrange inversion.** Let
  $\varphi(x)=\sum_k\varphi_kx^k$ and $f=x\varphi(f)$. Then $[x^n]f$ is the
  sum over plane trees with $n$ vertices of $\prod_v\varphi_{\deg^+v}$, where
  $\deg^+v$ is the number of children. The number of plane trees with $n_i$
  vertices of out-degree $i$, where $\sum_in_i=n$ and $\sum_i(1-i)n_i=1$, is
  $\frac1n\binom n{n_0,n_1,\ldots}$. TauCeti proves that, when $C(0)=1$, the
  series $M=C(zM)$ has as coefficients the sums over noncrossing partitions of
  products of block weights; with $f=zM$ this solves $f=z\varphi(f)$ for
  $\varphi_0=1$, indexed by noncrossing partitions rather than plane trees.
  Plane trees, the general weighted expansion and the degree-sequence count
  are absent.

* **15.6. Labelled trees.** For $n\ge1$, there are $n^{n-2}$ trees on the
  vertex set $[n]$ (Cayley) and $n^{n-1}$ rooted trees. The tree function
  $T(x)=\sum_{n\ge1}n^{n-1}x^n/n!$ satisfies $T=xe^T$. For $n\ge2$ and
  $d_1,\ldots,d_n\ge1$ with $\sum_i(d_i-1)=n-2$, the number of trees on $[n]$
  in which vertex $i$ has degree $d_i$ is $\binom{n-2}{d_1-1,\ldots,d_n-1}$.
  The number of rooted forests on $[n]$ with $k$ trees is
  $\binom{n-1}{k-1}n^{n-k}$, and the number whose roots are $1,\ldots,k$ is
  $kn^{n-k-1}$. Mathlib characterizes trees among simple graphs by
  connectivity and edge count and defines the exponential series; no
  enumeration of labelled trees or forests, Prüfer code, or tree function is
  present in either library.

* **15.7. Unlabelled trees (Pólya, Otter).** The generating function $t(x)$
  of unlabelled rooted trees by vertices satisfies
  $t(x)=x\exp\bigl(\sum_{k\ge1}t(x^k)/k\bigr)$, and that of unlabelled free
  trees is $t(x)-\frac12\bigl(t(x)^2-t(x^2)\bigr)$. Neither library defines
  isomorphism classes of rooted or free trees as a counted family, the
  multiset (Pólya exponential) construction on power series, or Otter's
  dissimilarity argument.

## 16. Coefficient asymptotics

Mathlib proves the Cauchy–Hadamard formula, Cauchy's integral formula with the power series of a function holomorphic on a disc, the binomial series of $(1-z)^{-a}$ for complex $a$, Euler's limit formula for $\Gamma$, and Stirling's formula $n!\sim\sqrt{2\pi n}(n/e)^n$ with Robbins' stepwise bound. TauCeti adds the radius of a power series with its Cauchy–Hadamard formula, $\Gamma(n+1+s)\sim n^sn!$, Stirling's formula for $\log\Gamma$ on sectors with error $O(1/|s|)$, the Euler–Maclaurin formula, and the transformation law of the Dedekind eta function. Item 16.1 is partly covered: Cauchy–Hadamard is present. Missing are Pringsheim's theorem, all coefficient asymptotics derived from singularities (meromorphic functions, singularity analysis, implicitly defined tree functions), the Stirling series with Bernoulli corrections, and the Hardy–Ramanujan asymptotic. All six items are selected. The section is analytic, but its theorems are the standard means by which enumerative generating functions yield asymptotic counts, which is why they are selected.

Sources: [mathematical synopsis](SYNOPSIS.md#16-coefficient-asymptotics); [coverage inventory](STRUCTURE.md#16-coefficient-asymptotics).

* **16.1. Exponential growth.** Let $f(z)=\sum f_nz^n$ be analytic at $0$ with radius of
  convergence $R>0$. Then $\limsup_n|f_n|^{1/n}=1/R$. If moreover all $f_n\ge0$ and
  $R<\infty$, then $z=R$ is a singularity of $f$: $f$ has no analytic continuation to a
  neighbourhood of $R$ (Pringsheim). The Cauchy–Hadamard formula is present in both
  libraries. The selected gap is Pringsheim's theorem. A short argument: if $f$ extended
  analytically to a disc around $R$, then the Taylor expansion at $R/2$, whose coefficients
  $\sum_{n\ge k}\binom nkf_n(R/2)^{n-k}$ are nonnegative, would have radius greater than
  $R/2$. Since all terms of the resulting double series are nonnegative, it may be summed in
  either order, so $\sum f_nr^n<\infty$ for some $r>R$, contradicting Cauchy–Hadamard.

* **16.2. Meromorphic functions.** Let $f$ be meromorphic in $|z|\le R$, analytic on
  $|z|=R$ and at $0$, with poles $\alpha_1,\ldots,\alpha_m$ in $|z|<R$ of orders
  $r_1,\ldots,r_m$. Then $f_n=\sum_j\Pi_j(n)\alpha_j^{-n}+O(R^{-n})$ with polynomials $\Pi_j$
  of degree $r_j-1$. Mathlib supplies meromorphic functions, the Cauchy integral formula and
  the power series of a function holomorphic on a disc, and the coefficients of
  $(1-z/\alpha)^{-r}$ through the binomial series; no coefficient asymptotic is stated. The
  argument subtracts the principal parts at the poles, whose coefficients are explicit
  quasi-polynomials in $n$ times $\alpha_j^{-n}$, and bounds the coefficients of the
  remainder, holomorphic on a disc of radius greater than $R$, by Cauchy's estimate on
  $|z|=R$.

* **16.3. Singularity analysis.** For complex $\alpha\notin\{0,-1,-2,\ldots\}$,
  $[z^n](1-z)^{-\alpha}\sim n^{\alpha-1}/\Gamma(\alpha)$. If $\alpha$ is real and $f$ is
  analytic in a $\Delta$-domain at $1$ with $f(z)=O((1-z)^{-\alpha})$ as $z\to1$ in that
  domain, then $f_n=O(n^{\alpha-1})$. The same holds with $o$ in place of $O$, and
  $f(z)\sim(1-z)^{-\alpha}$ gives $f_n\sim n^{\alpha-1}/\Gamma(\alpha)$. The libraries
  supply the binomial coefficients of $(1-z)^{-\alpha}$ and Euler's limit formula for
  $\Gamma$, from which the first claim follows by a short computation:
  $[z^n](1-z)^{-\alpha}=\alpha^{\overline n}/n!=n^\alpha/((\alpha+n)\,\Gamma_n(\alpha))$ with
  Euler's sequence $\Gamma_n(\alpha)\to\Gamma(\alpha)$. The transfer theorems require
  Cauchy's formula on a Hankel-type contour inside the $\Delta$-domain and are absent;
  $\Delta$-domains are not defined.

* **16.4. Implicit tree functions.** Let $\varphi$ be analytic at $0$ with nonnegative
  coefficients, $\varphi(0)\ne0$, $\varphi$ not affine, and suppose
  $\tau\varphi'(\tau)=\varphi(\tau)$ has a solution $\tau$ strictly inside the disc of
  convergence of $\varphi$. If $\varphi$ is aperiodic, the solution $y$ of $y=z\varphi(y)$
  satisfies
  $[z^n]y\sim\sqrt{\varphi(\tau)/(2\varphi''(\tau))}\,\rho^{-n}/(\sqrt\pi\,n^{3/2})$ with
  $\rho=\tau/\varphi(\tau)$. In particular $C_n\sim4^n/(\sqrt\pi n^{3/2})$ and
  $n^{n-1}/n!\sim e^n/(\sqrt{2\pi}n^{3/2})$. The libraries supply the Catalan numbers, the
  central binomial coefficients and Stirling's formula, from which the two examples follow by
  a short computation, but no general statement. The theorem needs the square-root
  singularity of $y$ at $\rho$ (analytic implicit function theorem and a local expansion),
  analytic continuation to a $\Delta$-domain by aperiodicity, and the transfer theorem of
  16.3.

* **16.5. Stirling's formula.** As $n\to\infty$, for each $m\ge1$,
  $\log n!=n\log n-n+\tfrac12\log(2\pi n)
  +\sum_{k=1}^{m-1}\frac{B_{2k}}{2k(2k-1)n^{2k-1}}+O(n^{1-2m})$. The libraries supply ingredients:
  TauCeti's sectorial Stirling formula for $\log\Gamma$ at $s=n$, with
  $\log n!=\log\Gamma(n)+\log n$, gives the error $O(1/n)$. Mathlib has the leading-order
  equivalence $n!\sim\sqrt{2\pi n}(n/e)^n$. The selected gap is the expansion with Bernoulli
  corrections; the case $m=1$ needs only the identity $\log n!=\log\Gamma(n)+\log n$. A short argument: apply TauCeti's Euler–Maclaurin formula of order
  $2m$ to $f=\log$ on $[1,n]$. The endpoint terms at $n$ give the displayed sum, since
  $f^{(2k-1)}(n)=(2k-2)!/n^{2k-1}$. The remainder integral converges on $[1,\infty)$ and its
  tail beyond $n$ is $O(n^{1-2m})$, because the periodic Bernoulli function is bounded. The
  constant is identified as $\tfrac12\log2\pi$ by Mathlib's Stirling limit.

* **16.6. Partitions.** The number $p(n)$ of partitions of $n$ satisfies
  $p(n)\sim\frac1{4n\sqrt3}\exp\bigl(\pi\sqrt{2n/3}\bigr)$ (Hardy–Ramanujan). Mathlib
  supplies integer partitions with product formulas for restricted partition generating
  functions and the Dedekind eta function, and TauCeti proves the transformation law of
  $\eta$ under $\mathrm{SL}(2,\mathbb Z)$. No asymptotic for $p(n)$ is stated. The proof
  uses the modular transformation of $\prod(1-q^k)^{-1}$ at $q\to1$, obtained from the eta
  transformation, together with a saddle-point or Tauberian argument (or the circle method).
  It is the central asymptotic result for partitions, though substantially analytic.

// What Hinoki proves and how (short paper).
//
// Format: the one of the BEEP paper. layout.typ, environments.typ, ieee-alpha.csl and
// scripts/bib_labels.py are unchanged copies of the files of the BEEP paper's source, and the lines below,
// up to the notation, follow the first lines of its main.typ.
// Sources of the content: the code of pull request 1021 of zcash/halo2 at commit 7a4b076f
// (2026-12-13), module halo2_proofs/src/plonk/hinoki, and its writeups writeups/Hinoki.pdf and
// writeups/PIOP.md at the same commit; the Recovery profile of pull request 605 of zcash/orchard
// at commit 084b825. The parameters of Section 5 (list sizes, queries, DEEP samples, bits of
// work, the count of 1,136 disclosed linear functions) were recomputed from the formulas of
// pcs/beep/mod.rs for that profile. The times and the proof size are the ones that the authors
// report in Hinoki.pdf, which were measured on Halo 2 commit 0af33e3f and Orchard commit 9d2d658f.
// Build: tinymist compile main.typ main.pdf   (or: typst compile main.typ)
// After adding an entry to bibliography.bib: python3 scripts/bib_labels.py

#import "layout.typ": *
#import "environments.typ": *

#show: trivial.init
#show: template.with(
  title: "[AI generated] What Hinoki proves and how",
  authors: (),
  date: "December 2026"
)
#show: theorems-per-section
#show figure.caption: set align(left)

// Link color
#let linkcolor = rgb("#1c8699")
#show link: set text(fill: linkcolor)
#show ref:  set text(fill: linkcolor)
#show cite: set text(fill: linkcolor)
#set enum(indent: 0pt)

// Define functions:
#let submission-mode = false

#let show-comments = if submission-mode {false} else {true}
#let show-ai-edits = if submission-mode {false} else {true}   // set to false to remove the colors
// The text of the first version is black. The first round of changes uses #aiedit (maroon, as in the BEEP paper);
// each later round gets its own macro and color, and an entry in the box after the abstract.
#let aiedit(body) = if show-ai-edits { text(fill: maroon, body) } else { body }
#let comment(author, color) = body => if show-comments {
  text(fill: color)[*\[#author:* #body*\]*]
}

#let albert = comment("Albert", purple)
#let todo   = comment("TODO", orange)
#let claude = comment("Claude", rgb("#00796b"))

// Notation
#let vb(x) = $upright(bold(#x))$
#let comfield = $FF_(2^128)$
#let eq = $sans("eq")$
#let MLE(x) = $sans("MLE")[#x]$
#let Enc = $sans("Enc")$
#let Tr = $sans("Tr")$
#let Relation = $cal(R)$
#let RHin = $cal(R)_(sans("Hin"))$
#let inp = $bb(x)$
#let wit = $bb(w)$
#let langle = $⟨$
#let rangle = $⟩$

// Abstract
#abstract[
  Hinoki @hinoki is a hash-based proof system for Halo 2 circuits over the Pallas base field, built on BitZ @bitz and BEEP @BEEP. We define the relation that it proves, which has polynomial equations modulo a 255-bit prime and gates over $FF_2$ on a committed vector of bits. Then we describe its protocol as a chain of reductions between claims on these bits.
]

// Box of the draft mode (a legend of the colors of the AI edits). It is not shown in submission mode.
// Add one entry per round of revision, typeset with the macro of the round.
#if show-ai-edits or show-comments [
  #block(width: 100%, breakable: false, stroke: 0.5pt + luma(140), radius: 2pt, inset: (x: 8pt, y: 5pt))[
    #set text(size: 8pt)
    *Colors in this draft.* An AI model wrote this note, at the author's request, from the code and the writeups of @hinoki. Text in black is the text of this first version. Later AI edits will be shown in one color per round of revision, each with an entry in this box, and removed text will not be shown. #text(fill: linkcolor)[Teal text] marks links. The colors and this box disappear when `submission-mode` is set to `true` in the source.
  ]
]

= Introduction

Hinoki @hinoki is a hash-based prover backend for Halo 2, proposed as part of the effort to make the shielded protocol of Zcash post-quantum. Its circuits are defined over the Pallas base field $FF_p$, where $p$ is a 255-bit prime, and they involve hash functions, which are natively defined over bits. Hinoki follows the BitZ approach @bitz, i.e. the prover commits to the witness as a vector of bits, and all the constraints are proved on these bits.

We describe the protocol of commit `7a4b076` of @hinoki (December 13, 2026), from its source code and its two writeups, and we give no completeness or soundness proofs. As of that commit, Hinoki has no soundness or zero-knowledge analysis of the whole protocol, see Section @s:numbers.

= What Hinoki proves <s:relation>

#paragraph[Notation.] We write $[k] := {0, dots, k-1}$. We let $q := 2^64 - 59$, a prime, $FF_(q^2) := FF_q [u]\/(u^2-2)$ and $comfield := FF_2[X]\/(X^128+X^7+X^2+X+1)$. The element $g := X$ generates $comfield^*$, of order $N := 2^128-1$. Given a vector of bits $vb(b)$, we write $pi_p (vb(b))$, $pi_q (vb(b))$, $pi_2(vb(b))$ for the same vector seen in $FF_p$, $FF_q$, $FF_2$, and we omit these maps when there is no risk of confusion. By $pi_p^(-1)$ and $pi_q^(-1)$ we denote the canonical lifts from $FF_p$ and $FF_q$ to $ZZ$. We use "eq" vectors $eq(vb(r), dot)$ and multilinear extensions $MLE(dot)$ as in @bitz.

#paragraph[Bits and slots.] The witness is a vector of bits $vb(b) in {0,1}^(2^n)$. We call #emph[slot] a pair $(o, w)$ with $1 ≤ w ≤ 255$ and $o + w ≤ 2^n$, and its #emph[value] is the integer $sum_(k in [w]) 2^k dot b_(o+k)$. Slots play the role of circuit cells.

#definition[The Hinoki relation][
  Let $n, S, J, I, G$ be non-negative integers, and let $(o_s, w_s)_(s in [S])$ be slots. For each $j in [J]$ let $c_j : FF_p^I -> FF_p$ be an affine map, let $vb(a)_j in FF_p^S$, and let $T_j$ be a finite set of tuples $vb(ell) = (vb(ell)_1, dots, vb(ell)_d)$ of vectors from $FF_p^S$, where $d ≥ 2$ may depend on the tuple. For each $h in [G]$ let $omega_h in [2^n]$ and let $lambda_h, alpha_h, alpha'_h : FF_2^(2^n) -> FF_2$ be affine maps. Let $E subset [2^n] times [2^n]$. The #emph[Hinoki relation] with respect to these parameters is
  $
    RHin := lr({
      lr(( cases(delim: #none,
        inp = vb(y) in FF_p^I \,,
        wit = vb(b) in {0,1}^(2^n),
      ) ))
      mid(|)
      cases(delim: #none,
        c_j (vb(y)) + langle vb(a)_j\, vb(x) rangle + sum_(vb(ell) in T_j) thick product_(i) langle vb(ell)_i\, vb(x) rangle = 0 " in " FF_p " for all " j in [J]\,,
        b_(omega_h) = lambda_h (vb(b)) + alpha_h (vb(b)) dot alpha'_h (vb(b)) " in " FF_2 " for all " h in [G]\,,
        b_a = b_(a') " for all " (a\, a') in E,
      )
    }),
  $
  where $vb(x) in FF_p^S$ is the vector of the values of the slots $(o_s, w_s)$, for $s in [S]$, seen in $FF_p$. We call the three types of constraints #emph[equations], #emph[gates] and #emph[bit equalities].
]<d:relation>

#paragraph[From a Halo 2 circuit to the relation.] At key generation, Hinoki compiles a Halo 2 circuit over $FF_p$ into parameters of $RHin$, where $vb(y)$ are the cells of the instance columns. Each gate of the circuit, specialized at each row, gives an equation. Copy constraints are resolved by storing the copied cells in the same slot, range checks are discharged by the widths of the slots (they are "free", as in BitZ), and lookups into the table of Sinsemilla become equations with products of three factors. Hash functions (BLAKE2b and BLAKE3 in @hinoki) are given directly as gates, where XORs and rotations are "free" since $lambda_h, alpha_h, alpha'_h$ are affine, and the bit equalities tie their bits with the bits of the slots.

= The protocol <s:protocol>

Hinoki is a non-interactive protocol for $RHin$, obtained by applying the Fiat-Shamir transformation (with BLAKE3) to an interactive protocol. We describe the latter in seven steps, each of which replaces the claims left by the previous ones. For the sake of clarity, we first assume that the prover sends its messages in the clear. In Hinoki they are masked, which changes Steps 3 and 4, see Section @s:masks.

#paragraph[Step 1: Commitment.] As in BitZ, the prover packs every $128$ consecutive bits of $vb(b)$ into an element from $comfield$, i.e. $M_i := sum_(j in [128]) pi_2(b_(128 dot i+j)) dot X^j$. It encodes $vb(M) = (M_i)_i$ with an interleaved Reed-Solomon code $cal(C)_0$ over $comfield$, and sends a Merkle root of the codeword $f_0$. Hinoki uses a proximity parameter beyond the unique decoding radius. Because of this, the verifier samples two random elements of a zero evader @BEEP, and the prover sends their values at $vb(M)$ (two out of domain samples).

#paragraph[Step 2: From the equations to a linear claim over $FF_p$.] The verifier samples $vb(tau) in FF_p^(ceil(log J))$, and we replace the equations by their linear combination with coefficients $eq(vb(tau), j)$. It consists of a constant, a linear function of $vb(x)$, whose value the prover sends, and a sum of products of linear functions of $vb(x)$. Prover and verifier run a sumcheck on the latter, where the products with $d$ factors are seen as the sum of the entries of an entrywise product of $d$ vectors. It ends in claimed values for the multilinear extensions of these vectors at a random point, which are linear functions of $vb(x)$. The verifier batches all the linear claims with random coefficients, and we are left with a claim of the form
$
  langle vb(W), vb(x) rangle = c quad "in " FF_p, quad quad "for some public " vb(W) in FF_p^S " and " c in FF_p.
$<e:pallas_linear>

#paragraph[Step 3: From $FF_p$ to $FF_(q^2)$ through limbs.] The claim @e:pallas_linear is a linear claim on $vb(b)$ over $FF_p$, which is too large to "fit" in the exponent of $g$. BitZ handles this by lifting the claim to $ZZ$ and projecting it to a random "small" prime @bitz. Hinoki instead splits @e:pallas_linear into $25$ small claims over $ZZ$.

Let $D := 2^20$. We write $pi_p^(-1)(W_s) = sum_(i in [13]) w_(s,i) dot D^i$, and the value of slot $s$ as $sum_(j in [13]) x_(s,j) dot D^j$, with $w_(s,i), x_(s,j) in [D]$, where each $x_(s,j)$ is the value of a slot. The prover sends integers $L_0, dots, L_24$, supposedly
$
  L_k = sum_(s in [S]) thick sum_(i + j = k) w_(s,i) dot x_(s,j) quad "in " ZZ, quad "for all " k in [25].
$<e:limb_sums>
The verifier checks that $L_k in [0, B)$ for all $k$ and that $sum_k D^k dot L_k = c$ in $FF_p$, and we replace @e:pallas_linear by the claims @e:limb_sums. Here $B ≤ 2^63$ is a bound on the right-hand side of @e:limb_sums for any $vb(b)$, fixed at key generation. Since $B < q$, @e:limb_sums holds in $ZZ$ if and only if it holds in $FF_q$.

The verifier samples $zeta_0, dots, zeta_24 in FF_(q^2)$, and we batch the $25$ claims into the claim $langle vb(K), pi_q (vb(b)) rangle = sum_k zeta_k dot L_k$ in $FF_(q^2)$, where $vb(K) in FF_(q^2)^(2^n)$ is public. Prover and verifier run a sumcheck on it, seen as the sum of $MLE(vb(K)) dot MLE(pi_q (vb(b)))$ over ${0,1}^n$. The verifier computes $MLE(vb(K))$ at the vector $vb(r) in FF_(q^2)^n$ of sumcheck challenges by itself, and is left with a claim of the form
$
  MLE(pi_q (vb(b)))(vb(r)) = y quad "in " FF_(q^2).
$<e:eval_claim>

#paragraph[Step 4: BitZ.] The claim @e:eval_claim is of the type that BitZ takes as input, i.e. a linear claim on bits whose weights are an "eq" vector. We look at $vb(b)$ as a matrix with $2^rho$ rows and $2^kappa$ columns, where $n = rho + kappa$ and $b_(i,j) := b_(i + 2^rho dot j)$. We write $vb(r) = (vb(r)_1, vb(r)_2) in FF_(q^2)^rho times FF_(q^2)^kappa$, so that the weight of $b_(i,j)$ in @e:eval_claim is $eq(vb(r)_1, i) dot eq(vb(r)_2, j)$, and $eq(vb(r)_1, i) = delta_(i,0) + delta_(i,1) dot u$ with $delta_(i,0), delta_(i,1) in FF_q$. As in BitZ, for each column $j$ and each $k in {0,1}$ the prover sends an integer $mu_(j,k)$, supposedly
$
  mu_(j,k) = sum_(i in [2^rho]) pi_q^(-1)(delta_(i,k)) dot b_(i,j) quad "in " ZZ.
$<e:folds>
The verifier checks that $mu_(j,k) in [0, 2^(64+rho))$ and that $sum_j eq(vb(r)_2, j) dot (mu_(j,0) + mu_(j,1) dot u) = y$ in $FF_(q^2)$, and we replace @e:eval_claim by the claims @e:folds. Both sides of @e:folds are below $2^(64+rho) < N$. Hence @e:folds holds if and only if
$
  g^(mu_(j,k)) = product_(i in [2^rho]) lr(( 1 + lr(( g^(pi_q^(-1)(delta_(i,k))) - 1 )) dot pi_2(b_(i,j)) )) quad "in " comfield.
$<e:exponent>

Prover and verifier run the GKR protocol for batched grand products of @bitz on the claims @e:exponent. Each factor is an affine function of one bit, and so GKR outputs a claim of the form
$
  langle vb(z), pi_2(vb(b)) rangle = c' quad "in " comfield, quad quad "for some public " vb(z) in comfield^(2^n) " and " c' in comfield.
$<e:binary_linear>

#paragraph[Step 5: Gates and bit equalities.] The verifier samples $vb(xi) in comfield^(ceil(log G))$, and the gates are replaced by their linear combination with coefficients $eq(vb(xi), h)$. It is handled as in Step 2, with a sumcheck on the sum of the products $eq(vb(xi), h) dot alpha_h (vb(b)) dot alpha'_h (vb(b))$, and it leaves claims that are affine in $vb(b)$. These, and a random linear combination of the bit equalities, are batched with @e:binary_linear, and we are left again with one claim of the form @e:binary_linear.

#paragraph[Step 6: Ring switch.] A sumcheck on @e:binary_linear reduces it to a claim $MLE(pi_2(vb(b)))(vb(r)') = y'$, with $vb(r)' in comfield^n$ and $y' in comfield$. Its left-hand side is $FF_2$-linear in the packed vector $vb(M)$, but not $comfield$-linear, and a ring switch @binius2 turns it into a linear claim on $vb(M)$ over $comfield$. Hinoki uses the variant from @tracepacking. Let $Tr: comfield -> FF_2$ be the trace. For each $k in [128]$ there are public $H_(i,k) in comfield$ such that the coefficient of $X^k$ in $MLE(pi_2(vb(b)))(vb(r)')$ is $Tr(sum_i H_(i,k) dot M_i)$. The prover sends $V_k := sum_i H_(i,k) dot M_i$ for all $k$, the verifier checks that $Tr(V_k)$ is the coefficient of $X^k$ in $y'$ and samples $gamma_0, dots, gamma_127 in comfield$, and we are left with the claim
$
  langle vb(v), vb(M) rangle = t quad "in " comfield, quad quad "where" quad v_i := sum_(k in [128]) gamma_k dot H_(i,k) quad "and" quad t := sum_(k in [128]) gamma_k dot V_k.
$<e:packed_claim>

#paragraph[Step 7: Opening with BEEP.] It remains to prove that $f_0$ is close to the encoding of a vector $vb(M)$ that satisfies @e:packed_claim and has the two out of domain values of Step 1. This is an instance, with three linear constraints, of the relation of the BEEP IOR @BEEP. Hinoki proves it with a BEEP version of Ligerito @ligerito, cf. @BEEP[Section 4.2], whose soundness requires list decodability of the codes, and not Mutual Correlated Agreement.

In it, the interleaved codewords of $f_0$ are folded into one, the prover commits to the folded message with a second interleaved Reed-Solomon code $cal(C)_1$, and the folds of the queried symbols of $f_0$ become linear constraints on it. After a second group of folds the prover sends the message in the clear. Before each fold the prover sends a few DEEP samples of the two halves of the current message.

= Masking <s:masks>

Hinoki aims at zero knowledge. For this purpose, each message that depends on $vb(b)$ is masked with a #emph[pad], i.e. a random value that the prover commits to in Step 1, together with $vb(b)$. The claims of Section @s:protocol become linear in $vb(b)$ and in the pads, and all of them are opened in Step 7.

#paragraph[Field elements.] A field element $a$ sent by the prover (a coefficient of a sumcheck polynomial, a claimed value) is replaced by $a + P$, for a pad $P$ from the same field, and the checks of the verifier that are linear in the messages become linear claims on pads. The last check of each sumcheck and of each layer of GKR involves a product of claimed values. These products are handled with committed multiplication triples @Bea91, each checked by "sacrificing" a second triple @DPSZ12.

#paragraph[Integers.] The integers $L_k$ of Step 3 and $mu_(j,k)$ of Step 4 are replaced by $tilde(L)_k := L_k ⊕ P_k$ and $tilde(mu)_(j,k) := mu_(j,k) ⊕ P_(j,k)$, where ⊕ is the bitwise XOR and each pad is a committed integer with as many bits as the range of the integer that it masks. The range checks are done on the masked integers. For bits $x, x'$ we have $x ⊕ x' = x + x' - 2 dot x dot x'$. Hence, writing $P_(j,k,i)$ for the $i$-th bit of $P_(j,k)$, and $sigma_i := 1$ if the $i$-th bit of $tilde(mu)_(j,k)$ is zero and $sigma_i := -1$ otherwise, we have
$
  mu_(j,k) = tilde(mu)_(j,k) + sum_(i in [64+rho]) sigma_i dot 2^i dot P_(j,k,i) quad "in " ZZ,
$<e:xor_mask>
and similarly for $L_k$. In particular, in @e:exponent the left-hand side becomes $g^(tilde(mu)_(j,k))$, and the right-hand side gets the extra factors $1 + (g^(-sigma_i dot 2^i) - 1) dot P_(j,k,i)$, which are again affine functions of one committed bit.

Moreover, the verifier can no longer check the equalities $sum_k D^k dot L_k = c$ in $FF_p$ of Step 3 and $sum_j eq(vb(r)_2, j) dot (mu_(j,0) + mu_(j,1) dot u) = y$ in $FF_(q^2)$ of Step 4, as all their terms are masked. The pads from $FF_p$ and $FF_(q^2)$ are committed as integers. Hence, by @e:xor_mask, the first equality is a congruence modulo $p$ on pad bits, and the two coordinates of the second one are congruences modulo $q$ on pad bits.

In general, let $sum_k r_k dot beta_k equiv e thick (mod m)$ be a congruence on committed bits $beta_k$, with public $r_k, e in [0, m-1]$. The prover sends the integer $Q$ such that
$
  sum_k r_k dot beta_k = e + m dot Q quad "in " ZZ,
$<e:congruence>
masked as above, and @e:congruence is proved in the exponent, as a grand product with the factors $1 + (g^(r_k)-1) dot beta_k$. Both sides of @e:congruence must be below $N$. For $m = q$ they are below $2^90$, as there are less than $2^24$ terms.

For $m = p$ they have about $280$ bits. In this case, after the prover sends the masked $Q$, the verifier samples three distinct random $64$-bit primes, and @e:congruence is proved modulo each of them, as above (BitZ uses one such prime). A nonzero integer of $280$ bits has at most $4$ such prime factors, and so a false @e:congruence passes with probability about $2^(-168)$. The five congruences are proved in the GKR protocol of Step 4.

#paragraph[The opening.] In Step 6, each $V_k$ is replaced by $V_k + Y_k^2 + Y_k$ for a pad $Y_k in comfield$, which does not change its trace, and the terms $Y_k^2$ are then removed from @e:packed_claim as in @tracepacking. The leaves of the Merkle trees are salted. Finally, the committed vector is not $vb(M)$ itself, where $vb(M)$ now includes the pads. It starts with $2048$ random elements $R_0, dots, R_2047 in comfield$, and each $M_i$ is stored as $M_i + nu_i dot R_(theta(i))$, where $nu_i ≠ 0$ and $theta(i)$ are derived from a seed that the prover sends (the #emph[compact mask] of @hinoki).

= Parameters, costs and status <s:numbers>

The benchmark of @hinoki is the Recovery circuit of Zcash. For it, $n = 22$, $rho = 16$ and $kappa = 6$, pads included. The slots lie in the first $44$ of the $64$ columns, and Steps 3 and 4 are run on these columns only. The code $cal(C)_0$ has $16$ interleaved codewords of a Reed-Solomon code of dimension $2^11$ and length $2^17$, and $cal(C)_1$ has $8$ of dimension $2^8$ and length $2^16$. The proximity parameters are $1 - 2^(-3) - 2^(-14)$ and $1 - 2^(-4) - 2^(-10)$, i.e. within the Johnson bound, with lists of at most $4780$ and $430$ codewords.

The verifier makes $37$ and $28$ queries, with $5$ or $6$ DEEP samples per fold, and in total the opening discloses $1136$ linear functions of the committed vector. The prover does up to $18$ bits of proof of work per challenge. We computed the list sizes and the numbers of this paragraph with the formulas in the code of @hinoki. According to @hinoki, with this work each round aims at an error of about $2^(-128)$.

The writeup of @hinoki reports, for another commit and on a MacBook M3 Pro with a single thread, $0.335$ s for proving, $87$ ms for verifying, and proofs of $62894$ bytes. The verifier is not succinct, since computing $vb(W)$, $MLE(vb(K))(vb(r))$, $MLE(vb(z))(vb(r)')$ and $vb(v)$ takes time linear in the size of the circuit.

As of this commit, @hinoki states that a soundness analysis of the composed protocol is still needed, and that zero knowledge is open. In particular, each $R_l$ masks several entries of $vb(M)$, and it remains to prove that the disclosed linear functions, together with the rest of the transcript, hide $vb(b)$.

#bibliography("bibliography.bib", style: "ieee-alpha.csl")

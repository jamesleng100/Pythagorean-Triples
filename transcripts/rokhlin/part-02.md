# Part II — Orbit cancellation and the role of one generator

Terence Tao’s *Reading the solution to Rokhlin’s problem on strong mixing*  
[Watch on YouTube](https://www.youtube.com/watch?v=IQ9-9sWgVno) · 57:40 · 23 December 2026

[← Part I](part-01.md) · [Series index](README.md) · [Original captions](raw/part-02.txt) · [Part III →](part-03.md)

> Edited from YouTube’s English auto-captions. The topic headings are editorial. Brackets mark supplied or uncertain wording. Use the timestamps to check the audio and on-screen mathematics.

## In this reading

- [00:02 · How Propositions 5.5 and 6.1 fit together](#t2)
- [01:37 · Characters and orthogonality](#t97)
- [07:06 · Mixing, zero entropy and the correlation estimate](#t426)
- [15:56 · Dissociated orbits and the entropy bound](#t956)
- [24:27 · A lattice model for the automorphism](#t1467)
- [31:00 · Classifying orbits on arithmetic progressions](#t1860)
- [42:48 · Polynomial orbits and the van der Corput lemma](#t2568)
- [51:38 · Why a single generator matters](#t3098)

<a name="t2"></a>

## How Propositions 5.5 and 6.1 fit together

[00:02](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2s) Hello again. So I'm resuming my reading of the Rokhlin paper. So last time we managed to identify a key proposition which is using the one-dimensionality. And it doesn't seem to be dependent on the bulk of the paper. So it's section six, Proposition 6.1. The proof is four, five… about five pages. So it's possibly something I can do in one hour.

[00:33](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=33s) I don't yet know exactly how it relates to the whole problem except that we did look at the final argument. And to prove the final argument, somehow you start with a counterexample to Rokhlin's theorem and you extend it and extend it until it gets some magic properties like saturation. And then somehow some special functions sᵣ(u) come out. And somehow they have positive mean.

[01:05](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=65s) But on the other hand, this Proposition 6.1 and the one-dimensionality of the group is somehow giving us, I mean, zero average and that's where the contradiction comes from. So hopefully by understanding 6.1, I will then understand more about this theorem. Probably the next step is to understand the other contributing Proposition 5.5, at least the statement of 5.5. But that will be for another time.

<a name="t97"></a>

## Characters and orthogonality

[01:37](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=97s) All right. So let's start reading here section six. Okay, we have a mixing system and another probability space. Okay. Right. So we've got a system X with some shifts, another system Y… or it's not a system, it's just a probability space, and [a map x to X] just giving some measure. Okay. All right, so there's a probability measure $\mu_X$ on X and it's given by some space here. So that's kind of like an extension except that there's no shift currently here. We just have a measure space.

[02:27](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=147s) All right. Sure. Okay. This is presumably the data that is coming from the previous sections. But okay. Then we have some countable abelian group, so maybe like the integers or something. Then we have a bunch of character type objects. Yeah, so these look like characters. I mean, χ is the standard name for a character. These are functions with norm one. Yeah, they're indexed by the group. They are almost multiplicative. So $\chi_{\ell}\chi_{\ell'}$… Well, if it was multiplicative, it would be $\chi_{\ell+\ell'}$, but there's some constant in front.

[03:07](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=187s) Okay? And they have mean zero other than the zero character. Okay, so that's a familiar thing. Yeah, so if you have a compact abelian group G, compact abelian group, then yeah, the Fourier characters, yeah, so then Ĝ is a discrete group. And yeah, every frequency in Ĝ gives you a character, $\chi_\xi$. So for me, the Pontryagin dual of a group is just the space of homomorphisms, the continuous homomorphisms from the group to the torus.

[03:44](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=224s) And then you get these characters and by construction, they have mean one. The zero frequency the zero character is one and they are completely multiplicative. But they're orthogonal to each other, which is equivalent to saying that they all have mean zero other than the zero mode. Right.

[04:17](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=257s) So these properties, by the way, this one implies that $\chi_{-\ell}$ is the conjugate of $\chi_\ell$. And so from once you have the mean zero property, this tells you that $\langle\chi_{\ell},\chi_{\ell'}\rangle$, the inner product, is zero if ℓ ≠ ℓ′. Just from the previous properties. Okay, so those are the standard Fourier type orthogonality conditions. And so we're assuming the same type of thing here. It's just that you have this extra constant that shows up.

[04:44](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=284s) Probably you could get rid of this constant if you wanted. You could pick some origin x₀ in here and just normalize all the $\chi_\ell$’s to be one at that point and then that would normalize these constants to be one. But I guess these constants are kind of harmless, so they're just going to let them be. This type of situation, one way to generate this kind of family is to take a system and look at the eigenfunctions.

[05:16](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=316s) Okay, so look at all the functions where a shift is given by some character times χ. So these are the eigenfunctions. And so lambda is going to be an element of the dual of the group G that is acting on your space. If your system is ergodic, then it's easy to show that and you can normalize χ to be of unit magnitude by dividing out by the magnitude.

[05:44](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=344s) If [the system] is ergodic, you can show that there's basically only one eigenfunction per character up to constants. And that's why you get this kind of multiplicity up to constants. That is a standard thing that happens. Yeah, so you don't see it in the case of groups because groups have a distinguished point, the origin, and you can normalize all the characters to be one at the origin, so you don't get this extra point.

[06:08](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=368s) But in a more general system, it's not natural to distinguish one point as a special origin. And so you get this extra constant. But okay. So we have a bunch of characters. I'm going to think of them as like eigenfunctions. But they're not assuming any eigenfunction properties. So there's no axiom about what a shift does to a quote-unquote character. So these are kind of generalized characters if you wish.

[06:38](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=398s) Okay. as I said, yeah, so these properties tell you that these are all orthogonal. So this is an orthonormal system. Doesn't have to be a basis. It could only span some of the… So for example, the span of the eigenfunctions in the system, those are called the almost periodic functions. And for a compact system, they are all the functions in L², but for other systems, they're only a special subfamily.

<a name="t426"></a>

## Mixing, zero entropy and the correlation estimate

[07:06](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=426s) Okay, proposition. So suppose that X be a mixing two-sided, I guess that means invertible, finite-alphabet stationary process. Okay, so they're using the language of stationary processes, or maybe switching back and forth. I mean, I can see they're using both ergodic theory notation with integrals and so forth, but also probability notation. That's fine. I'm fluent in both languages, so I'm happy to use both probability and ergodic theory. Finite alphabet. Okay, so basically a bunch of coins. Okay, so X is yeah.

[07:38](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=458s) So if the alphabet is just zero and one, it's just a bunch of coins which are either heads or tails. Indexed by a one-dimensional… In fact, it's important that it's the integers. So okay, so we just have a stationary process. Entropy rate zero. Okay, so not too many… Yeah, so this is measure-theoretic entropy, not topological entropy, but the way I'm thinking of it intuitively is that there's just not that many patterns. You know, in a block of length n, you don't really get all 2ⁿ patterns.

[08:13](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=493s) Or if you do, most of them are extremely uncommon. So, morally there's only like subexponentially many patterns that actually show up in any reasonable sense. That's kind of what entropy zero means. So these systems are kind of deterministic. A good example of a zero-entropy process is that you pick some irrational number like root two. And you can pick yeah, you pick some random shift and you ask when is this say in the interval from zero to one half?

[08:47](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=527s) Okay? And sometimes it will be, sometimes it won't be. This is what's called a Bohr set. Now, or the indicator function of a Bohr set. And that is a stationary process. In terms of ergodic theory, it corresponds to the rotation by root two mod one on the unit circle starting with some base point alpha. And that is a zero entropy system. If you want to specify a block of length n, you only need to specify alpha to accuracy like one over n.

[09:14](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=554s) And so you only need like log n sorry, you only need yeah, about log n bits of data to specify this entire n-bit string. Right? So that's sublinear in n. So that is a this is a zero entropy system. Okay, so take a zero entropy system. Take a centered finite-valued one-site function. Okay, so for us, you know, think of f as just the value of the coin basically at some point.

[09:46](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=586s) So maybe yeah, f is just going to be like maybe plus one or minus one equal chance of each. It's just the value of the coin, [unclear]. And then you have this coupling x here, which is this sort of poor man's extension, just an extension without a shift. So yeah, there's no useful shift on the upstairs space. Every family satisfying (60). Okay, so there's oh okay, yeah. So and then every orthonormal system here every automorphism.

[10:20](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=620s) Oh, okay. So this space of characters is indexed by L and there is itself an automorphism [of the group], G. So maybe I think of it as a conjugation or something. Okay. No idea where that conjugation comes from. Okay, so the frequencies themselves. Okay, so I'm thinking of L as kind of frequencies. And there is some symmetry, some dynamics on the frequencies themselves. There is a single shift acting on the frequencies. Okay, so what are we doing here? Make some more space yourself.

[11:07](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=667s) Okay. All right, so there's frequency space and then there is our original space and then there is… Okay, actually I need more room. And so I pick a random X. Okay, η is the measure up here. Okay, and the characters actually live on this space, on the extended space. Okay. All right. Not downstairs as I thought. Okay, so there's an extension. The extension contains characters. You pick a random point.

[12:02](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=722s) You shift. Okay, but the function lives down here. Okay, so actually technically x is the point down here. The point here is not given a name, or y, I guess. Pick a point y, push it down here, shift it by a shift… So you shift x around but you also shift the frequency. So if this frequency is being indexed by a point in frequency space and it's also being moved around by some automorphism.

[12:45](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=765s) There's no assumption on the automorphism. It could be the identity, it could be something else. It just has to be an automorphism of this group. Okay. All right. I have in mind my mental picture is L is something like a lattice maybe and G is like an element of the special linear group. That's maybe the kind of mental picture I have in mind here. So in time you change both r and the frequency.

[13:20](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=800s) And the claim is that the average of the absolute values goes to zero. So this is saying that when you shift this function and you also shift the frequency that these are basically orthogonal. You know, these go to zero for almost all r. That's another way of thinking about this. Just bearing in mind that this function has to be lifted up to Y because this function lives in Y, so this inner product really is taking values in Y.

[13:59](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=839s) Which to be pedantic. Okay. So F on average is orthogonal. Okay, so Okay. So if G was the identity, this would follow from the ergodic theorem, I think. Yeah. So F itself has mean zero. And we assume mixing which implies ergodicity.

[14:27](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=867s) Yeah, so we know that all these averages on average this goes to zero, let's say in L², and then if you had a fixed character, then you would also get so strong convergence [implies] weak convergence. These guys would go to zero in mean. Okay, yeah, and mixing would also give you yeah, mixing would give you that actually these go to zero. In fact, because we're strongly mixing, this is for all r. But the thing is that you're also allowed to rotate the frequencies around a bit.

[15:04](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=904s) And you still get orthogonality. So it's sort of excluding what you can't have is a situation where F is like a character. Yeah. So you're excluding the situation where the shifts behave like some sort of dynamics on the frequencies. Okay? So it's like saying that you can't have any kind of situation where shifting a frequency gives you a different frequency. All right,…

<a name="t956"></a>

## Dissociated orbits and the entropy bound

[15:56](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=956s) Okay. So there's apparently the proof splits into three cases. So maybe there's probably some sort of structure–randomness dichotomy. That's a fairly common Although there's three of them. Normally you have two, but it's a trichotomy. Okay. One is called dissociated orbit. Okay. This is the orbit of [a] frequency. And then non-dissociated case splits into arithmetic progressions or a polynomial. Okay, I think that gives me some clue as to what's going to happen. It's additive combinatorics. So even though this is not these are not Fourier characters, this has the smell of Fourier analysis.

[16:42](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1002s) I mean, these properties are close enough to those of Fourier characters that write something here. All right. Okay. Dissociated. Okay, this is a standard definition. A bunch of vectors are dissociated if so, if you have a bunch of vectors ℓ₁, ℓ₂, ℓ₃, you can form all their partial sums and it gives you subset sums and it gives you this cube. And if all the sums are disjoint, then you say that you say it's dissociated, that there is no non-trivial relation between them. So a good example is the powers of two.

[17:24](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1044s) The first few powers of two are dissociated. There is no yeah, no two sums of this set collide. Okay, so yeah, in contrast, an arithmetic progression is highly non-dissociated because there are lots and lots of collisions, like, you know, 1 + 4 = 2 + 3, that kind of thing. All right. Yeah, and so dissociated sets yeah, so this is classical theory of lacunary Fourier series. Yeah, so when you have a bunch of characters and they're all lacunary or dissociated, then they behave like i.i.d. random variables.

[18:07](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1087s) So in particular, there's very strong concentration of measure. Like if you're summing a bunch of characters, they'll be you get square root cancellation almost always. You know, because of [unclear] inequalities and things like that. So, yeah, the theory of dissociated sums of characters is quite well understood. All right. Okay. And yeah, these are projective characters. That's what it means to be characters modulo this constant, but that constant I think is completely harmless.

[18:44](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1124s) All right. So, the main lemma seems to be this guy here. Okay, so we're going to take yeah, this looks… It's an abstraction of the previous statement now phrased in probabilistic language. Okay. Or so the mixture of probability theory, there's still one integral sign, but you really should call that an expectation now because we're using probability theory language now.

[19:23](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1163s) All right. So, this is saying that if you have a bunch of random variables F₁ up to, say, Fₙ and they're discrete, let's say taking values in say -1 for example. And they have they're low entropy. Okay, so zero entropy. Okay, so the combined Shannon entropy of this whole tuple is sublinear. Okay, so you don't flip too many coins to create this sequence. Then on average, you and then you pick yeah, and then you pick a whole bunch of dissociated frequencies.

[20:07](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1207s) Then usually the nth function is basically orthogonal to the nth frequency to the nth character. That this goes to zero. This is yeah, it goes to zero for most time. Okay. Now that it reminds me a little bit of the when I worked on the Chowla conjecture many years ago, I introduced this thing called the entropy decrement argument. I bet there's going to be a playoff between the entropy and some sort of Chernoff-type or [unclear] bound here.

[20:46](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1246s) In fact, yeah, I can see that's the math that's coming up here. Okay. This proof is written in sort of the I should probably read it from the backwards first. Okay, this is a Chernoff-type bound. But it's saying that when you take a bunch of okay, a bunch of weights, what are these wₘ’s?

[21:32](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1292s) Yeah, if you take any sort of bounded weights, if you take a bounded linear combination of dissociated characters, so this is like a lacunary Fourier series, you ask when is it huge? Well, what So this sum is at is by triangle inequality, whatever this sum is. Okay, so they bound by N. So if I average this bound by one. But square-root cancellation suggests that actually this sum should be √N most of the time.

[22:05](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1325s) So it really should be 1/√N. And central limit theorem heuristics suggest it should be Gaussian with this standard deviation. So if you ask how how likely are you to have a massive outlier where you are basically epsilon, then you should have Gaussian type behavior and indeed you do. And this is a very familiar Chernoff-bound-type right hand side. Okay, so I'm just going to call it a Chernoff-type bound. Concentration of measure.

[22:35](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1355s) And that's what dissociation buys you. You prove it by the moment method and that it looks like that's what they're doing it. All right. Yeah, so this is standard. Okay, so these sums are usually not big. Okay, I that Okay. Yeah, I know this is an entropy net argument is the next thing. Yeah, so Yeah. So this random variables it has zero entropy. So usually it has a subexponential it's going to concentrate in a subexponential number of words.

[23:11](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1391s) But each word has only an exponentially small chance of correlating and then you just take the union bound and this exponential gain beats this subexponential loss. Okay. So this All right. This is standard. Okay. So yeah, this is the entropy net argument. Plus a [Chernoff-type] bound [unclear]. Okay. Very common in random matrix theory for instance. Okay. Right. So zero entropy means that yeah, you are orthogonal to any bunch of characters that obey dissociation.

[23:56](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1436s) Another way to think about it in the contrapositive, okay, if you are dissociated, then these characters behave like independent coins which have a lot of entropy. And so it's very hard for a zero entropy sequence to try to correlate with a very highly entropic sequence. And this is kind of the quantitative view of that. Okay. So that is fine. Okay. Yeah, so in the dissociated case then we're fine.

<a name="t1467"></a>

## A lattice model for the automorphism

[24:27](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1467s) Yeah, so as I said, the picture I have in mind is that this group L I'm thinking is a countable abelian group. So actually, I mean, we have a structure theory of countable abelian groups do we? No, we only have it for finitely generated. Well, it so we're not assuming it's finitely generated, but my mental model is that of a finitely generated lattice like this.

[24:52](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1492s) You could also have torsion, but okay, this is one example. And so the automorphism group of this is the special linear group, special linear group. And automorphisms of a lattice come in various flavors. There's this kind of hyperbolic parabolic and elliptic, roughly speaking, types of operator. Okay, so in the case of SL₂, definitely there's this exact split. Yeah, $\mathrm{SL}_d$ is more complicated.

[25:29](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1529s) It kind of depends on whether you have eigenvalues that are bigger than one or less than one on the unit circle. So for example, the Fibonacci matrix I think has eigenvalues the golden ratio and its complement. And so what happens when you have some you know, the orbit increases exponentially in one direction and decreases exponentially in another. Okay, Fibonacci's rabbits, they will multiply.

[26:06](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1566s) You know, yeah, if you plot the number of rabbits in one generation to the next, they'll go like this. They increase exponentially, so they're basically lacunary. So they would basically be dissociated. And so this is what I call a hyperbolic matrix. It because there's at least one eigenvalue bigger than one. And the moment you have some exponential growth somewhere, that's going to create Sorry, this is not no, this is not the… This is 1, 0.

[26:39](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1599s) Okay. Yeah, so the sort of hyperbolic case which will create lacunarity. Oh, now I begin to see why there's three cases. Okay. Parabolic ones are where this is sort of a Jordan block at frequency one. So that this matrix is the quintessential example, not to be confused with the Fibonacci matrix. This is the shear matrix. So yeah, it just things just get sheared linearly.

[27:18](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1638s) Maybe possibly the one goes down here or okay, but yeah, you know, (x, y) goes to, like, (x + y), that kind of thing. Right, and so orbits are now linear and they grow linearly rather than exponentially. And so you get arithmetic progressions show up. And I remember arithmetic progressions were mentioned. And then finally yeah, you get the elliptic operators, so things like rotations. Okay, where things just go round and round in a circle.

[27:55](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1675s) Or an ellipse, if you like. And yeah, so orbits stay bounded and there's some periodicity. Yeah, so I imagine here this is where the mixing, the strong mixing will show up. Okay, so in the hyperbolic case, it was the zero entropy that was doing most of the work. That was the hypothesis that was load-bearing. Okay, but probably in the periodic case, the characters are basically almost constant. And then you get some mixing. Okay, and then there's intermediate case where this kind of polynomial growth.

[28:27](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1707s) And not sure what happens there. Okay. Yeah, so lots of trichotomies exist. This hyperbolic, parabolic, elliptic trichotomy exists all over mathematics. So, you know, of course, you know the conic sections. You know, there are three classical conic sections, hyperbolas, parabolas and ellipses. That's related. Yeah, if you took continuous flows rather than discrete flows, you would actually see these shapes show up.

[29:00](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1740s) Yeah, there's hyperbolic geometries, parabolic geometries, or which are flat, okay, and elliptic geometries. Negative curvature, zero curvature, positive curvature. So you know, we always have these sort of three archetypes of dynamics or geometry or arithmetic. It's just yeah, it's there's even a whole MathOverflow thread all about collecting examples of these three this trichotomy. And this is everywhere in mathematics. I think Arnold also has a very nice article on this. Anyway, that's a digression.

[29:39](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1779s) Okay. Let me just go back to the summary. A finite relation either produces affine progressions or polynomial progressions and mixing handles the polynomial case. Oh, all right. Oh, this is going to be like a [unclear] theorem. Okay. All right. Okay. 6.2 This Okay. The steps below have predecessors in Rokhlin's compact group argument. What is 15?

[30:23](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1823s) All right. Old book, old paper. Okay. I don't think I need to read it right now. Okay, it's 11 pages and it's in Russian, although language is no longer a barrier anymore. All right. But it this looks self-contained and not in Russian, so Okay. Now, you can't exactly use I this mental model I had was kind of assuming that there's no torsion here. And so I could write things in terms of matrices and things without any difficulty.

<a name="t1860"></a>

## Classifying orbits on arithmetic progressions

[31:00](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1860s) All right. So there is an alternative here. Okay, so there's a dichotomy, okay, that automorphisms Okay, yeah, so if you have a group L, a frequency and it's moving around by an element, there are three types of dynamics. One is the dissociated case where these sums become disjoint. So that's what I want to call the hyperbolic case. I'm somewhat surprised that it is completely dissociated. I would have assumed that you need to like maybe pass to a subsequence or something to get dissociativity, but okay. You get full dissociativity. Or you get partial dissociativity. Okay. So, if you're not dissociated, then you can subdivide into subprogressions where you're dissociated.

[31:51](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1911s) Why don't you just include part one in part two? It's sort of weird that they. That is a strange choice. This just seems to be the P equals one case of this, if I'm not mistaken. All right. Sometimes AI proofs are just slightly there's some redundancy. It could come from the fact that there's a lot of backtracking that is not visible to the final reader. But somehow the AI doesn't cover its tracks perfectly.

[32:33](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1953s) To be honest, human authors can do that too. If they're not super careful with their proofreading, sometimes you can see these sort of strata of older arguments which was somehow not caught in the various rounds of proofreading of a paper. So but yeah, so this is really one this is really a dichotomy rather than a trichotomy. Okay. So yeah, this is sort of essentially dissociated up to sparsification.

[33:12](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=1992s) No. It's like, you know, dissociation roughly speaking is kind of like saying that you want the nth power to behave like 2 to the n or faster. That's sort of that's not exactly what dissociation means, but once you grow faster than 2 to the n in particular, then the nth element is larger than all the previous ones. Even if they all line up by the triangle inequality. And that's good enough to imply dissociativity.

[33:39](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2019s) If you're only growing exponentially at a slower rate, say [unclear] to the n, then you can't immediately say that you're dissociated because now there's enough elements in your in previously to sum up and cancel the element that you're currently looking at. But if you sparsify to I don't know, every 100th element or something, then you can upgrade a slowly exponential sequence to a rapidly exponential sequence.

[34:06](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2046s) So that's that. And you know, for this type of problem here, if you can already show this type of cancellation on arithmetic progressions, you know, like say on every arithmetic progression mod 100, you just add them all up and you get the whole thing anyway. So passing to a progression is kind of almost a free move.

[34:31](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2071s) Okay. It's like in group theory, you know, you often when you do geometric group theory, you work virtually. You say, I always pass to a finite index subgroup and I don't care if there's a finite piece which is not abelian, as long as you're virtually abelian or virtually solvable or whatever, I'm happy. So yeah, this is like saying I'm virtually dissociated. All right. So both of these are the hyperbolic case. And in the other case, you get polynomial behavior.

[35:01](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2101s) Yeah, what is… Okay, j is fixed, p is fixed, m is the time variable. Okay, so the once you pass to an appropriate subprogression, so you are virtually the orbit behaves like a polynomial in m. Yeah, so Sorry, yeah. So a is ranging over some fixed range. j is also ranging over some fixed range. And m only enters in by these binomial coefficients, which are polynomials in m. So this is saying that you have polynomial behavior.

[35:42](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2142s) Okay. Right. So that's completely reasonable. It's like an ODE. So if you have a constant coefficient ODE, let's say. So as you learn in your first ODE class, you know, if you have some constant coefficient ODE, you solve the characteristic polynomial equation. You ask for homogeneous solutions. There's basically two types of solutions. There's exponential solutions and there's polynomial solutions. Okay? I mean, you can have combinations. Okay? You can have polynomial and exponential. Okay?

[36:15](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2175s) And you have sinusoidal ones as well. Okay? Wait a minute. Okay, so right. So if you're solving ODEs, you get these three types of behavior. You get the hyperbolic behavior, exponential growth, exponential decay. You get sinusoidal behavior or you get polynomial behavior. Now here, we're only getting two of the three. So we're getting hyperbolic and sort of parabolic. That's parabolic are the that sort of give the polynomial behavior.

[36:47](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2207s) But we're not getting the elliptic, the periodic type behavior. And I think I know why. I did spy, I think in the previous, yeah, I saw Kronecker's [root of] unity criterion come up before. Yeah, that there are elliptic operators in say $\mathrm{SL}_d$, but there's not many of them. Yeah, so if you're elliptic, that means that all your eigenvalues live on the unit circle. Then all your orbits are bounded.

[37:20](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2240s) Okay? So, you know, your sinusoid, you know, you if you had a continuous time evolution, you would move around in some ellipse or some toroidal type orbit or something. But we're also discrete. We are in a discrete group. So, once you're bounded, you actually only your orbit is actually finite and therefore periodic. And so once you pass to a subprogression, you're actually constant.

[37:49](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2269s) So the elliptic case doesn't actually show up once you in the discrete world. But it's the elliptic case are basically periodic and you can so in particular, it's virtually polynomial. Okay. So, every orbit is either virtually hyperbolic or virtually polynomial. Yeah. So this is a very standard dichotomy. You know, Tits alternative, I think is also kind of vaguely of this type. Yeah, algebraic orbits tend to either be some exponentially growing or polynomially growing.

[38:22](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2302s) It's very hard to get intermediate growth for orbits. You can get intermediate growth for other things. So famously there are these groups that are finitely generated and have the volume growth is intermediate growth. But usually this is a dichotomy that you're polynomial or exponential but nothing in between. Okay. So this is basically algebra. Yeah, so the one thing which is kind of impressive here is that there's nothing assumed about this L.

[39:00](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2340s) Normally, yeah, so I mean if L was actually a lattice, then you're just analyzing matrices and you talk about eigenvalues. And yeah, so you know, these eigenvalues are algebraic integers or Galois conjugate or something. And either there's a there's an eigenvalue bigger than one outside the unit circle, in which case it's hyperbolic. Determinant is one here, so if they're not if there's nobody outside the unit circle, then there's nobody inside the unit circle, so they're all on the unit circle.

[39:30](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2370s) But then there's this famous theorem of Kronecker which yeah, that the only algebraic integers that are on the unit circle, if you have an algebraic integer which is sort of absolutely on the unit circle, so every Galois conjugate is also on the unit circle, then it has to be a root of unity. There are no other algebraic integers on the unit circle. And the reason is because it's a dynamical proof.

[39:55](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2395s) If you had an algebraic integer where all the conjugates are on the unit circle, its [unclear] matrix is an element of $\mathrm{SL}_d$ which is elliptic. You know, it all the orbits are bounded and therefore by what I said, they're periodic. And if they're periodic, then the eigenvalues have to be roots of unity. So Kronecker's theorem is a dynamical theorem in disguise. Okay, and so somehow even though L is not a lattice, we are still going to proceed. Or probably because we can like lift to a lattice or something. Okay.

[40:30](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2430s) So the proof is just an algebraic. Okay, so if you're not dissociated, then there's a relation, okay, that your original ℓ and a finite number of images of it have a relation. And so that means the orbit is already given by a linear recurrence. Yeah, so the final guy is just some combination of the previous guys with integer coefficients. So that already makes the orbit finite rank.

[40:57](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2457s) That means that every single future point in the orbit is just a linear combination of the first q of them. So, we are effectively in a finite rank situation. So we effectively are in ℤᵈ times a torsion group. But torsion we can probably get rid of by this by virtualization. We just sort of pass to a subsequence or subprogression where the action on the torsion group is trivial. Yeah, that's a kind of standard thing. Yeah, so we just work virtually.

[41:33](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2493s) Yeah, so we now have this characteristic equation. Yeah, so it is exactly like solving an ODE at this point, your linear ODE, just like in your undergraduate class. There is a characteristic polynomial. Yeah, so we have a lattice automorphism and as I said, you can classify it. If it's hyperbolic, then yeah, you can sparsify it to grow faster than two and now it's dissociated. If there's no expanding eigenvalue, then the eigenvalues are [of modulus] one and then by [Kronecker's theorem] they're all roots of unity.

[42:10](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2530s) So that's all Yeah, so all the eigenvalues they if you raise them to a large enough power, so if you sparsify, then all the eigenvalues are one. So now your matrix is unipotent. So G is unipotent and then when you raise to a unipotent power, yeah, that the Taylor series stops after some finite steps and you get a polynomial that All right. Okay, so this is actually just it's actually standard linear algebra. Sorry, and Kronecker's theorem. Okay, so this is a classification.

<a name="t2568"></a>

## Polynomial orbits and the van der Corput lemma

[42:48](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2568s) All right, so the dissociated and virtually dissociated cases are already handled and what's left is the polynomial case. Okay, so remember we're trying to understand how these shifts… [We] want to understand the inner products with these orbits. Okay, and now we can assume that this is basically a polynomial. This is basically a polynomial in L. Okay.

[43:21](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2601s) Oh, this is the polynomial mixing lemma, probably. Yeah. So a long time ago, you know, Bergelson and Leibman, I think. Or maybe Yeah, okay. They have a paper called, I think, “Weakly mixing [PET].” Yeah, so you probably don't… This is maybe overkill for what's needed here. But they introduced this technique which to prove what they call the polynomial ergodic theorem, PET.

[44:01](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2641s) And I think I mean, it's a very useful technique, but if the system is say is at least weakly mixing, they're able to show things like you can take averages, you can take one function and then you can take another function shifted by any polynomial. And in fact, you could take multiple averages and as long as the polynomials are all distinct and let's say one of them has mean zero, you can show that these guys go to zero for almost all n.

[44:33](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2673s) And it comes from using the van der Corput lemma. The van der Corput lemma says that if you have a it's an abstract lemma. If you have a bunch of vectors, let's say in some Hilbert space, and they're bounded. And you want to show that on average they go to zero.

[45:02](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2702s) It suffices to show that… I think, yeah, if you can show that all these inner products go to zero for non-zero h, then there's a little Cauchy–Schwarz trick that lets you get Yeah, so and so this is kind of like a derivative operation. So sort of roughly speaking, like if you want to prove something like this, let's say just for two shifts, you apply this van der Corput thing and roughly speaking, you can replace this polynomial with p(n + h) − p(n).

[45:37](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2737s) Other things get worse. You have sometimes if you have n functions, the functions sort of double. So you get this kind of hydra type behavior where you can improve one polynomial by differentiating it, which lowers the degree. But the price you pay is that you kind of double the number of functions that you have to play with. But that's still a win. If you keep doing this over and over again, eventually it will terminate.

[45:59](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2759s) I think this idea predates Bergelson and Leibman. I realized, you know, so you know, there's much earlier work of Weyl on equidistribution of sums like you know, exp(2πi p(n)). Now, if you want to just control averages like this, you can again control this by the van der Corput lemma and you can replace these sort of averages by you can replace the polynomial by differences and just lower the degree.

[46:24](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2784s) So once you understand linear equidistribution of linear polynomials, you get quadratics and then cubics and so on and so forth. So now that we have polynomials here, I'm assuming that we're okay, it's going to be a van der Corput. So there's this is standard. Yeah, so the statement is yeah, you pass to a progression. If you take yeah, I guess if you sparsify a if you replace a shift by a power, it's still mixing, right?

[47:00](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2820s) Strong mixing persists under refinements. Okay, yeah, that's trivial. Okay, yeah, so it's a free move. You can always replace T with a power if you like. So this P is you should just ignore. Yeah, so this orbit once because you're strongly mixing, the orbit yeah, cannot behave like polynomials. Polynomials so polynomial dynamics are very far from mixing. A good example of a polynomial dynamics is a skew shift.

[47:31](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2851s) If you take a two-torus and you just take a shift, you know, horizontally you shift by alpha and vertically you shift by X. Okay? So that's a skew shift. You know, the nth orbits, if you take the nth orbit here, you get linear behavior in the first coordinate and quadratic behavior, I think something like nα, or nx + (n choose 2)α, something like that. You get a quadratic behavior here. But these systems are very not mixing.

[48:06](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2886s) These are non-mixing systems. In fact, they have eigenfunctions, okay? Each exp(2πix) is an eigenfunction and eigenfunctions are the antithesis of mixing. They no matter how much you shift them, they are they stay constant on themselves. And they don't become orthogonal to themselves. So polynomial systems are opposite to mixing. They are what's called distal.

[48:33](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2913s) And yeah, so this was saying, yeah, so this polynomial characters that's like a distal system and then these are so you're saying that mixing systems are disjoint from distal system. Yeah. So this lemma probably is would already be true even if we have weak mixing, but we have strong mixing which is but of course implies weak mixing. Okay, this with it's an induction on degree, that's a standard thing here. So, if this polynomial is constant, then you're integrating a constant and just plain old mixing would let you win.

[49:15](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2955s) Sure. Okay. You just need one function to have mean zero and then the inner product will be zero. And then for the deterministic phases, all right, yeah, you do some standard tricks. This absolute value is slightly annoying, so you replace it with a phase. Fine. And then as I said, use the van der Corput lemma. If you want to show that you know, we're trying to show that a bunch of things have mean going to zero, it suffices to control pair correlations.

[49:43](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=2983s) And when you work out what the pair correlation is, it's a similar expression to what you started with, except that your polynomial has been replaced by a difference. And now you are one degree lower. And you use the van der Corput lemma, which they're actually spelling out. This, by the way, is another feature of AI writing, at least in the current state of the art, is that they often state standard things. Well, I here at least they do actually tell you what it is.

[50:13](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3013s) Okay. I mean, if I was writing this, I'd just say, you know, by the van der Corput lemma, I would not have to I would not do all this. I mean, this is the van der Corput inequality here. Okay, actually that was a lot less painful than I expected. Okay, so this lemma is actually quite clean. So, to summarize, if you have both zero entropy and mixing, then you are orthogonal to any orbital frequencies out there.

[50:50](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3050s) Yeah, and the reason is that these orbits come in two flavors. There's a hyperbolic orbits and there's parabolic orbits. No, maybe virtually parabolic. Okay, so the virtual is used to absorb the elliptic case. And here you get dissociativity. And you can use the entropy arguments. Okay, so that's standard. In the parabolic case, you get polynomial orbits. Okay, and you use van der Corput. Okay. So actually these are all kind of textbook ergodic theory methods here.

<a name="t3098"></a>

## Why a single generator matters

[51:38](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3098s) Now, one thing that kind of bothers me though is Oh, okay. And this is where the one-dimensionality comes from. Aha. Okay. So, where it's used. There's this one generator. Okay, yeah. So what was important was that there was one generator G that generated the entire orbit here. And so you just need to analyze the eigenvalues of this one matrix if you wish.

[52:09](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3129s) G. So, it's really important that your group is rank one. It's generated by one element, which basically means it's the integers. This is infinite. If you had ℤ², you'd have two separate generators. Probably yeah, like once you have two generators, then after time, you know, if you look what happens on at scale N, the entropy bound would no longer be like o(N), it'd be o(N²).

[52:47](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3167s) And the fact that and whereas the Chernoff bound would still only gain you one exponential, but now you're losing subquadratic exponential. And so yeah, you lose in this case. So the concentration this side of the argument doesn't work. I imagine the parabolic case would still work. But also now there's going to be intermediate cases like where one generator is hyperbolic and one is parabolic. It's going to be a big mess.

[53:13](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3193s) And if you work with my other example, if your group was the function field version of the integers, then there's not one generator. This is an infinite rank group. There's one generator for each power of T, and they're just completely unrelated. They would all be nilpotent, unipotent. They would all be cube roots of unity. So individually each one each orbit is fine, but there's just a whole there's an infinite number of them. And there just isn't this dichotomy.

[53:49](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3229s) Okay, so it is this dichotomy. I mean they call it a trichotomy, but as I said, it's really a dichotomy, which is the one-dimensional feature. Okay, so there so I'm already actually that already satisfies my biggest question about this proof is that how could this paper solve the 1D case when we have counterexamples in higher D or function fields?

[54:18](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3258s) It's because of this lemma, okay? That in 1D there's only one generator and there's only two behaviors of a generator of frequencies. There's you have it's hyperbolic or parabolic virtually, nothing in between. And this doesn't really work in higher dimensions, but also the entropy balance is not in your favor once you are in higher dimensions. So it's really important that there's only one generator. Okay. So that is Proposition 6.1.

[54:52](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3292s) So the whole game now is yeah, so if you have a counterexample to the Rokhlin conjecture, you have to somehow create a bunch of characters. You create a bunch of characters with some automorphism obeying such that you have positive correlation for many r’s and that will contradict this one-dimensional lemma here. So, and so that's presumably what this Proposition 5.5 is. So I just to peek ahead. 5.5 Well, all right. It's got a lot of terminology that I don't know yet.

[55:36](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3336s) Like, okay, I have a vague idea what an array object is and whatever, but the whole point is that yeah, it creates what they call a witness. They are creating a bunch of projective characters for which these correlations have positive correlation. Positive mean. Okay, and okay. Oh, they're living on the edge a little bit because they don't have okay, it's a non-measurable representation. That sometimes happens. Interesting. Okay, so it's going to be a somewhat technically delicate thing. How many pages? That's page 32.

[56:20](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3380s) The construction starts It starts on page four. So, we're down to about 29 pages of to go out of the original 40. So still a fair bit of work to go. But we've made a lot of progress. Okay, so okay, so the easy half of the argument I now think I understand. Yeah, so the hard part is the structure part which doesn't it's not specific to one dimension, I don't think.

[57:09](https://www.youtube.com/watch?v=IQ9-9sWgVno&t=3429s) And yeah, that's more to do with the work of my student Tim Austin. That seems to be the and also Host–Kra. And also this Candela-Szegedy theory of nilspaces. Yeah, so it looks like something I could actually handle with more with further reading. All right, so I will stop here. Yeah, this I don't think I need to consult an AI for this. I think I'm good. All right.

---

[← Part I](part-01.md) · [Series index](README.md) · [Original captions](raw/part-02.txt) · [Part III →](part-03.md)

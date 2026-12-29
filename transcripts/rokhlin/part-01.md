# Part I — From Ledrappier’s example to the proof for the integers

Terence Tao’s *Reading the solution to Rokhlin’s problem on strong mixing*  
[Watch on YouTube](https://www.youtube.com/watch?v=t1E8AyvHLdI) · 1:17:47 · 21 December 2026

[Series index](README.md) · [Original captions](raw/part-01.txt) · [Part II →](part-02.md)

> Edited from YouTube’s English auto-captions. The topic headings are editorial. Brackets mark supplied or uncertain wording. Use the timestamps to check the audio and on-screen mathematics.

## In this reading

- [00:02 · Weak mixing, strong mixing and the question of higher orders](#t2)
- [07:29 · Ledrappier’s example in two dimensions](#t449)
- [11:48 · Function fields and the problem with carries](#t708)
- [19:00 · First look at the proof for the integers](#t1140)
- [27:45 · The Pinsker factor and zero entropy](#t1665)
- [34:13 · Saturated extensions and algebraic structure](#t2053)
- [43:59 · From shifted processes to arrays](#t2639)
- [53:21 · Conditional Markov operators and Host–Kra theory](#t3201)
- [1:00:00 · Where one-dimensional time enters](#t3600)
- [1:06:20 · Comparing readings of the proof](#t3980)

<a name="t2"></a>

## Weak mixing, strong mixing and the question of higher orders

[00:02](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2s) Hello again. So I'm here to read another paper. This time it's about a problem that I played with about 15 years ago called Rokhlin's problem. And I had a blog post about it at the time. So it's a problem which is reasonably well known in ergodic theory. There's not too much literature on it because people didn't actually make that much progress on the problem, but it was solved recently by AI, unsurprisingly.

[00:30](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=30s) But it is a question which compares the distinction between strong and weak mixing. So let's see if I have the… Okay, I don't have the definition of weak mixing here, but the setup is that of a measure-preserving system. So you have a group G acting on a measure space X in a measure-preserving way. There's a measure μ and there's some shifts. There's an action.

[01:04](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=64s) And if you're ergodic… Hang on, let me switch. I can't write. Well, actually maybe I can. Let's see if this works. Can I write? Oh, I can write. All right. Then it's fine. Yeah, so you have a system and you have shifts acting on it for various group elements. Now, you can take a set A and a set B.

[01:32](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=92s) Okay? And you know, if they're independent, then of course the measure of the intersection of A and B is equal to the measure of A times the measure of B. But normally you do not expect independence. If you start moving B around and if your system is what's called ergodic, then the ergodic theorem tells you that on average you get independence in the sense that if you take the mean, this converges to μ(A)μ(B).

[02:10](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=130s) Okay, so it doesn't mean that the individual A and shifts of B are independent, but sort of in a very weak average sense they are. This is what the ergodic theorem tells you actually more precisely the mean ergodic theorem. Then there's a better property called weak mixing, okay, which says that actually individually they converge for almost all n. So all n outside of a set of density zero, so for 100% of n's you get independence. So independence on average in a better sense than ergodicity.

[02:51](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=171s) And then there's strong mixing which doesn't say almost all n, but actually for all n you get mixing. Another way to think about mixing is in terms of stationary processes. So let's say the group is actually the integers. There's an identification between measure-preserving systems and stationary processes. So you can take X and you take a random point x in your space and then you just look at this orbit Tx, T²x and so forth.

[03:30](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=210s) And sometimes it will lie, if you take a set A, sometimes it will lie in A and sometimes it won't. And so you can track out of all the integers n okay, do you lie in A or not? And so maybe sometimes you lie in A and sometimes you don't. Okay, so it's like you have these coins which are sometimes heads or tails. So there's an A coin which is heads some of the time.

[03:50](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=230s) So n you should think of as time. And sometimes this light or coin flips heads and sometimes it flips tails. And then you have another coin, a B coin, which is doing something else. The process is stationary, which basically means that at any time if you look at the distribution of these events, they look the same no matter what time you observe these processes. So that's what the measure invariance becomes.

[04:21](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=261s) And what strong mixing means for instance is that if you look at the coins that are available near one time, let's say t₁, and the coins that you see near time t₂, that this distribution here and the distribution of coins here become asymptotically independent as the gap between the times goes to infinity. So there is no persistent memory in this process. There is nothing… You can take all the measurements you want near time one and that gains you no new information about what's going to happen at time t₂.

[05:03](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=303s) So that's what it means to be strongly mixing, strongly two-mixing. Now, actually, so this is actually a weakly mixing of order two and strongly mixing of order two. You can define strongly three-mixing where instead of having two shifts, you have three events and three shifts. And you let N and M go to infinity separately. And you also need the difference between N and M to go to infinity. And there is an analog of weak mixing and an analog of strong mixing.

[05:35](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=335s) Now, there's a very nice argument using what's called the van der Corput lemma, which is basically a fancy Cauchy-Schwarz that says that once you're weak mixing of order two, you can do a little Cauchy-Schwarz and you get weak mixing of order three, four, five, and so forth. Weak mixing implies weak mixing of all orders. And that's a very useful fact. It's the foundation of Furstenberg's structure theory for ergodic systems, which leads to things like an ergodic-theoretic proof of Szemerédi's theorem, many other consequences.

[06:10](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=370s) But it's a natural question to ask whether this is true for strong mixing, that if you are strongly mixing of order two, are you strongly three-mixing? So what this means is that if you take three times which are all separated from each other, is it true that knowledge of the first two epochs of time does that give you any information at all about the third process, the third epoch, if these separations are [unclear]?

[06:43](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=403s) And so this was unknown. So let's see if I can how do I stop? Yeah, so this was Rokhlin's problem, whether strong mixing implies strong mixing of order three, and you can also ask for four, five, six, and so forth. But even three was unknown. There were special cases. So for special systems, rank-one systems with a singular continuous spectrum. So systems that were somehow a little bit rigid…

<a name="t449"></a>

## Ledrappier’s example in two dimensions

[07:29](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=449s) There were examples. One reason why this problem is hard is because there are near counterexamples. So in particular, there's a famous example of Ledrappier that if you replace the integers by ℤ², so in two dimensions, the conjecture is false. And well, okay, I gave it here as… Yeah, it's easiest to describe as a process. Sorry.

[08:03](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=483s) So now instead of a one-dimensional time, you've got a two-dimensional lattice, ℤ² and you've got all these lights or coins which are on and off. Okay? And so what's happening here is that at every point (n, m) there is if you like, let's say a light. Okay. Taking values in 𝔽₂, it's on or off. And you could talk about the Bernoulli process where they're just on and off randomly with no correlations. But we do impose a particular correlation.

[08:32](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=512s) We impose the Pascal's triangle relation that the light at any given point is the sum of the previous two lights. Let me do it from the other end. Okay. So maybe you can sort of randomly you know, go on, off, on, off. And then okay, let's say on is one and off is zero. And this so you add these two, you get an on. You add on and on, you get an off. Okay. And you can sort of fill in this you know, just fill in the Pascal's triangle mod two.

[09:05](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=545s) And that's the process. Yeah, so there's a way to set this up so that it can actually be infinite. So this is like an infinite one way to think about it is Pascal's triangle mod two. Pascal's triangle mod two very famously has this Sierpiński triangle. Yeah, this is one of the things that maybe if you liked math as a high school student and you were bored in your math class, you would do all these things.

[09:38](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=578s) But yeah, you get these kind of triangles, this fractal triangle of ones and zeros. It's called a Sierpiński carpet or Sierpiński triangle. And what this process is, it's basically sort of taking a random you sort of zoom in randomly on this Pascal's triangle and you'll see what patterns of ones and zeros you get and you get something like this. So this is a random process of ones and zeros. It takes just a little bit of effort to actually make it well defined as an infinite process.

[10:08](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=608s) I can define a finite chunk of it, but these finite chunks are compatible and there's a Kolmogorov extension trick. You can make it infinite. And it turns out to be strongly mixing that if you look at two different portions of this random Sierpiński triangle, nothing that shows up here is related to anything that shows up here. And usually when you take three distinct locations, the same is true on average, you are weakly mixing of order three. That if you take three random locations in space, there is no correlation between them.

[10:46](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=646s) But because of the magical Pascal's triangle, this Pascal's triangle relation iterates that if you take a specific triple of locations, an isosceles right triangle where the side length is a power of two. It turns out that there are long-range correlations between triples of points. The light here, light here and light here must sum to zero. So for example, this light, two, four, this light and this light sum to zero.

[11:14](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=674s) Okay. So there are occasional long-range correlations, very sparse, but they're there. And that destroys strong mixing. It doesn't destroy weak mixing, which has to happen, but it destroys strong mixing. So there is this counterexample. So if you want to positively answer Rokhlin's problem, you must somehow use the one-dimensionality of time. It does not work. This is not a statement that holds for arbitrary groups. Okay. Clear this. Okay.

<a name="t708"></a>

## Function fields and the problem with carries

[11:48](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=708s) The purpose of this blog post was to observe that there's a very similar situation happening in a more one-dimensional setting that you can adapt Ledrappier's example to the function field version of the integers. Okay. So this is a famous divide in mathematics between, you know, number fields and function fields. And sort of a huge chunk of mathematics kind of splits up into these two flavors. So number fields are things like well, okay.

[12:29](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=749s) And then there's rings of integers inside the number fields. Okay, so things like the integers and then things coming from the integers, you know, like okay rationals, integers, you know, integers [unclear], you know, Gaussian integers, whatever. Okay, so there's lots of number fields. A lot of classical number theory happens over here. But then you have function fields. So polynomial rings. You take like all the polynomials of, say, one variable over a finite field.

[12:55](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=775s) And then you can do fancier things. You can do curves like elliptic curves over this ring and whatever. And you can also basically so the algebraic geometry of finite fields shows up a lot. And this is sort of huge parallel between number fields and function fields. Many statements that are true or suspected to be true for number fields are true for function fields and vice versa.

[13:20](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=800s) And often progress has come by proving… But the function field case is usually easier. The function field case gets resolved first. Famous example, Riemann hypothesis. Riemann hypothesis for function fields. Well for $\mathbb{F}_q(t)$ itself, it's trivial. But for all the other sort of variants of function fields, this was done by Deligne back in the 70s. And for number fields, it's almost complete now this year, mostly due to AI. But the same pattern everywhere, abc, Fermat's Last Theorem, yeah, whatever.

[13:53](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=833s) Yeah, so what I observed was that yeah, so the natural analog of integers is polynomials over a finite field. You know, they're both unique factorization domains. A lot of things are very similar. They got a norm. But I observed that if you replace the integers by this sort of [unclear] equivalent 𝔽₃[t], then you can modify the Ledrappier example. And yeah, it's a very similar example. Yeah, so now you're you're indexed by 𝔽₃[t]. At every point you have a light which is taking values in 𝔽₃.

[14:34](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=874s) And I just impose an infinite number of constraints that yeah, these constraints that if you take arithmetic progressions of length three and whose spacing is a power of T is the generator of 𝔽₃[t], and you ask that these guys sum to zero, it turns out that this is basically Ledrappier's example in disguise. And you can show that it is strongly two-mixing but not three-mixing. Okay, so I won't go through the examples any further here. This is not too complicated.

[15:12](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=912s) So, I actually spent or maybe I will yeah, so highlight some of the comments I made. Okay, so as I said, the function field case you can also think of as a dyadic model for the integers and in many cases they serve as a good guide. But 15 years ago, I did try fairly hard to adapt this example to the integer case. And I kept failing. There was some somehow these constraints in function fields, they don't interact with each other.

[15:45](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=945s) It sort of has to do with the fact that if you so function fields, so the relationship between the integers and function field. So, if you look at an integer in base three, okay, a₀, a₁, a₂, a₃, so okay, so it's just a string of digits zero, one, and two, which terminate at some point. And if you look at an element of 𝔽₃[t], then it's very similar. It's got a linear term, a constant term, [unclear] $a_d t^d$.

[16:25](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=985s) Okay. And so, if you just in terms of numerals, both 𝔽₃[t] and the integers are basically both represented by finite strings of digits [0, 1, 2]. So as far as numeral representations are concerned, they are almost well, they're in bijection for instance. But like if you want to add two polynomials, you know, b₀, b₁, so forth. You just add the digits term by term.

[16:57](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1017s) You know, so if it's a digit two here and a two here, you add them up and you get a one because it's addition mod three. And if you want to add two numerals base three, it's the same procedure, but except there's a carry operation, right? So, you know, if you add two and two here, you get a one, but now you need to carry the one over to the next digit. The fancy name for this is that you have a cocycle, a non-trivial cocycle in the addition law.

[17:23](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1043s) But you all know this as carry. So basically the only difference between integers and function fields here is that in function fields you don't carry when you add or multiply. But in the integers you do. So that is yeah, but that little carry operation, it makes a big difference. It turns out that these operations are kind of decoupled from each other in the function field case.

[17:48](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1068s) And there's a certain trick [unclear] where it's very important they don't interfere with each other. But this very innocuous carrying operation ruins this example. I tried many weird fixes to this, but I could not create a counterexample in the integers. I eventually gave up. And I wrote this blog post instead. Let's see, is there any other comments I make on this blog post?

[18:20](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1100s) Yeah. So I tried for example relaxing this equality to a more thermodynamic model where you make a penalty like you say this is sometimes zero and sometimes non-zero and try to increase the temperature. And I couldn't get everything to line up at the same time. Yeah, so I was playing with these kind of Ising-type models. Okay. So my final opinion from 15 years ago was that a ℤ-counterexample is constructible, but one would use a very delicate and finely tuned structure to achieve it. So that was my conclusion from 2011.

<a name="t1140"></a>

## First look at the proof for the integers

[19:00](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1140s) Okay, so it turns out I was wrong. So let's go to… Yeah. So this year it turns out by AI that in fact on the integers the transformation is actually once you're strongly mixing of order two, you're in fact strongly mixing of any order. There are no Ledrappier-type examples in the integers. So this is a proof I have not… I've deliberately avoided actually looking at the proof or summarizing it.

[19:32](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1172s) It is… it is 40 pages. The previous AI-generated proof that I read was five pages and that took an hour to read. So by linear extrapolation, this paper might take eight hours to read, though I don't know. So I have no idea what's how this is going to proceed. I will probably need to use other AI tools to move forward in this. So I'm so I have not looked at this paper at all.

[20:01](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1201s) So this is a cold reading of this paper. My main interest here is so at some point they must use a special property of the integers which is not shared either by ℤ² or by function fields. And so what I'm curious about primarily is where is that used? Now, I could just ask, you know, [unclear] my AI for that, but I think for the purpose of actually understanding what's going on, it's better to do things the traditional way and actually exercise my brain.

[20:34](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1234s) Now, the table of contents… It's not super [unclear]. Entropy is going to be used and okay, conditional locality or it's not clear what these terms mean. AI-generated proofs often invent their own notation, bespoke notation, which is a little hard to decipher. Okay. The last part is where somehow they start to emphasize that there's exactly one dimension. So that should be important somehow. Oh, dissociation will show up. That's [unclear] combinatorics.

[21:29](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1289s) Okay, well, let's see. All right. Yep, definition of mixing. All right. So by the way, one reason I chose this paper is that I did do a literature search. There wasn't much follow-up work. I mean, part of the problem is that there's now hundreds and hundreds of interesting papers out there that no one has read and understood. And we just have this massive backlog for the first time in history. And it's getting worse because just new papers are being dumped into this backlog every day.

[21:59](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1319s) And many nice results are being neglected. You know, honestly, at this point, there's almost no marginal value now to proving new results. If we could devote more of this AI attention to actually digesting results that have already been established, that would actually be a more useful contribution. But anyway, All right. So the main theorem is, yeah, Rokhlin's [conjecture] is true for all orders and you don't need any assumption like ergodicity or standardness. Yeah, not that those were considered to be all that essential anyway.

[22:38](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1358s) Okay, and then there's an extension yeah to Koopman operators. All right, yeah, so when you have a shift on a space you get what's called a Koopman operator which is also called T and it acts on every Lᵖ space and all it is that T of F is just defined to be F composed T. Sometimes you some people like to use F composed T inverse instead of F composed T. It's a left or right convention.

[23:10](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1390s) It doesn't really make much difference. You might think why the inverse? If you do the inverse then when you shift an indicator function the indicator shifts forward. But if you compose without the inverse then the sets pull backwards. So either functions go forward and sets go backwards or sets go forward and functions go backwards. And we like both functions and sets so we have to make a choice. But it's not super important.

[23:39](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1419s) So the Koopman operator has lots of nice properties. It's a contraction on Lᵖ. It preserves positivity. But you can work with more general flows where you relax some of the assumptions. So classically [unclear] measure-preserving systems are deterministic. Every x maps to exactly one point Tx. But you can talk about sort of more Markovian type processes where every x maps to some randomly selected Tx.

[24:14](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1454s) And that is no longer technically a measure-preserving system but it still has a Koopman operator. So it seems like there are generalizations but I'll skip that. Okay. All right. And then some history. Yeah, in particular the example is mentioned. Okay. There's a sentence which is potentially useful to come back to later.

[25:10](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1510s) It sounds like there is some precedent relating to Furstenberg's work with joinings. A joining when you have one system with a shift and another system with a shift, then you can join them together to some shift on the product space which projects to the shifts on the factors. For example, you can always do an independent joining where the measure here is just the product measure here. But you can have other joinings.

[25:43](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1543s) For example, X and X, there's a diagonal joining where the measure is just the measure on the diagonal. And so it's just like when you take two random variables, you can either couple them independently or couple them dependently. So joining is basically the ergodic theory analog of coupling in probability theory. So there is a [unclear] theory of joinings. And… Okay. So just judging from this, joinings will be used.

[26:18](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1578s) Which is not good news for me actually because I've never played with joinings myself. So I will have to use my brain a bit when that comes up. But all right. Suppose k is the least failing order. Well, I think for me k is going to be three. Okay, so I mean, I'd be really happy to understand why two-mixing implies three-mixing.

[26:45](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1605s) Okay, so they've written the paper for all orders. It occurs to me that I maybe could have gotten AI to condense this paper by specializing it to k = 3 and then reading that. But well, okay. I will just proceed with the original paper. This is one ability that modern AI gives us is that, you know, it used to be that writing papers was so expensive that there's just one paper and everyone had to read that one paper.

[27:14](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1634s) But everyone now can sort of generate their own version of a paper and read that instead. But well, I mean, maybe I'll do that in a future video. It may be that I'll have to take several sessions to get through this paper. All right. So for me k is three. There is I would Oh. Okay, so this is a reduction.

<a name="t1665"></a>

## The Pinsker factor and zero entropy

[27:45](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1665s) The Pinsker factor reduction apparently. Reduction to the zero entropy case. Oh. Oh, this may be related. Okay. There's all right. My former student Tim Austin worked on something called Furstenberg's conjecture or something. Yeah, there's a whole theory of entropy of factors which I have not looked at but maybe it's going to be relevant here. Okay, but there's by some standard reduction, you can assume zero entropy.

[28:27](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1707s) Okay, so entropy. Yeah, so if you have an integer process and let's say you got a bunch of coins, you got you know, you can think of an if you have just a one coin, a certain process is just a whole string of zeros and ones. And you can take like a block of size N and you can just then you've got a random variable, an N-bit string. And it could be that this random variable is very it's completely random.

[28:55](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1735s) There's no relation between them and then you've got an entropy of N log 2. But there may it may be very structured. There may be constraints, you know, maybe knowing this guy and this guy, there might be the Pascal's triangle type relation. And the total number of words available could be reduced or they could or very biased. And so the entropy may be much less than N log 2.

[29:15](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1755s) And so but asymptotically it will the total entropy of all the information you can measure in time N will grow linearly in N by the subadditive ergodic theorem or something. And there'll be a certain number that shows up and this is called the entropy of the system. Yeah, so the entropy of the Bernoulli system of just independent coins is log two. Biased coins or coupled coins would have some entropy less than log two. Some systems are zero entropy. They're very rigid. There's not much randomness involved.

[29:51](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1791s) You don't have to keep generating… So entropy is kind of a measure of how much random number generation, how many coins you need to flip to generate this process per unit time. Okay. So apparently you can reduce to the zero entropy case, finite alphabet. So just a finite number of coins basically. Mixing well sure, I mean that's what we're assuming, two-mixing. And we're assuming failure of three-mixing.

[30:23](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1823s) Okay, so centered one-site functions. Okay, so functions that are coins basically. With product correlations divergent. Okay, so you have some coins. Okay, so in ergodic theory language you'd have functions whose means are zero but whose averages, you know, f₁ · Tⁿf₂ · Tᵐf₃ are bounded below, let's say for some sequence of N and M for some subsequence. Okay. Some special sequence of N and M which are diverging from each other.

[31:01](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1861s) Okay. Single limit joining with this failure but independence of all proper… Okay. Yeah, so in terms of processes, I get the feeling that the proof may look better if you think of them probabilistically rather than ergodic-theoretically. Yeah, you got these sort of three coins at different locations and they are coupled. They have this triple coupling, but pairwise they are independent. Yeah, okay. Yeah. So yeah, independence of all proper marginals does not force it to be the product.

[31:39](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1899s) Yeah, so you've got [unclear]… So in probabilistic terms, you've got three random variables, they are pairwise independent but not jointly independent. That's the whole problem. Pairwise independence does not imply joint independence. The classic example is you take three coins, X₁, X₂, X₃, think of them as elements in 𝔽₂ and the constraint is that they sum to zero. This is the classic example. So basically, the joining in 𝔽₂³ is that of a hyperplane.

[32:20](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1940s) Okay? And then any two of these guys are unconstrained. So this constraint is a triple constraint. If you don't know X₃ and you only look at X₁, X₂, this constraint doesn't tell you anything about X₁, X₂. So when you project to this so the probability measure is the uniform measure on this hyperplane. When you project onto the marginals, any two-dimensional projection is uniform, but globally you're not uniform. So we have three coins whose distribution looks something like that.

[32:50](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=1970s) Then there is some you keep resampling and okay, repeated limits at sums of n layouts. So Okay, there is some power here. Okay, you're going to have to take many you're going to sort of flip coins many times and create something on a big law in a high-dimensional space which has got all kinds of independence properties at small scales, but okay, but not at high scales. All right.

[33:29](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2009s) No symmetry under permutations of axes is assumed. Yeah, I bet there's going to be various limiting parameters n1, n2, n3 they're going to infinity. It and probably there's going to be multiple limits taken in order and the ordering will be important. You can't always assume that you can interchange limits. Okay, so we're going to create some high-dimensional model or something of this process that is not too unusual. Furstenberg-type of recurrence analysis, it really plays these kinds of games fairly often.

<a name="t2053"></a>

## Saturated extensions and algebraic structure

[34:13](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2053s) We enlarge these laws. Okay, so we're going to add more randomness. Oh, I recognize this is my student Tim Austin introduced saturated extension. Okay. Oh, they're going to use that theory. Okay. Yeah, so yeah, a measure-preserving system often there are sort of variables that are not independent or not conditionally independent, but there are ways to extend the system to a bigger system, basically by adding more random variables. So like add sort of like hidden variables in physics.

[34:54](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2094s) And it can make things that were not conditionally independent become conditionally independent conditioning on these new variables. And there is yeah, my student Tim Austin introduced this notion of a sated extension which is a particularly convenient way to add sort of all the hidden variables that were not in that were not explicit in the previous in the original system. They were not measurable in the previous system. You have to sort of make some choices basically flip some coins that were not available initially.

[35:27](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2127s) a little bit like the probabilistic method in combinatorics. And it makes the system a lot better. And he was able to prove various nice theorems. It they become a lot easier when you go to the above system. So there are various non-traditional non-standard ergodic theorems that had short proofs you know, so for example, norm convergence for multiple commuting shifts, I had a quite a complicated proof of that and Tim came up with a proof using sated extensions.

[36:00](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2160s) Okay. All right, there's going to be a high-dimensional system and then you're going to extend it into this sated extension preserving independence. Okay. That's all very well and good. So far nothing is using the one-dimensionality. So that isn't Okay. So yeah, this is the structure part. Okay. Many theorems in ergodic theory now proceed by a sort of two-step procedure where you take your initial ergodic system, you maybe massage it a bit like maybe pass into a sated extension and you try to classify it.

[36:42](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2202s) You often these systems once you set it up the right way have got lots of nice algebraic structure, you know, you get things like nilsystems show up. There's lots of algebraic structure that emerges. And then once you have kind of a structural description of your space in terms of some algebraic object like a nilsystem, then you analyze the nilsystem algebraically.

[37:05](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2225s) And that's kind of where things like knowing whether you're in one dimension or high dimension starts making a difference. Often the structure theory doesn't care too much. Sometimes it does, but sometimes it doesn't care too much what group [unclear] your space, but the later part will. Okay. Yeah. All right. So you have yeah, you essentially what was sated, although they call it saturated. Yeah, okay. It's kind of a conditional independence type of statement.

[38:02](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2282s) Now, this is really something for my student Austin to go through. I would love it if he would write an exposition of this article, but anyway, whatever. Okay. The next step orthogonal lines of functions. Okay. Not sure exactly what's going what's happening here, but it reminds me a little bit of these things called Gowers box norms, but I there's going to be cubes and parallelepipeds showing up. I'm sure.

[38:49](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2329s) Okay, but it's hard to tell yet, but I there's probably going to be cubes of random variables which obey various constraints on rectangles and you're going to slice them. This is all part of what you might call Gowers–Host–Kra theory. I can imagine that this type of stuff is going to show up. But… Okay. So vaguely curious about the word operator here. There may be.

[39:31](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2371s) There was another OpenAI result about I think the transformer where somehow they managed to recast everything in terms of operators and Schatten norms and it was very pretty. And I'm just wondering whether it just well it's just at this point it's just a single word and I don't really know what it's going to hint at yet. All right. [Unclear] the contradiction.

[40:39](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2439s) Okay. I'm guessing that each there's going to be some big high-dimensional block up here where you have a shift and probably there's going to be all these different sub powers of the shift which will become kind of semi-independent shifts on this block. One difference the key difference between the integers and 𝔽₂[t] which I'm pretty sure is going to be used here is that well one is okay I basically the I think the key thing that's going to be exploited here this it's not explicit but I'm guessing at some point what's important is that ℤ is Archimedean and [the function field] is not Archimedean.

[41:43](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2503s) This is related to this carry operation [mentioned] before. So the Archimedean property says that if you take a small number and a big number and you just keep adding the small number to itself eventually the small number gets bigger than the big number. Okay, that's the Archimedean property, but that is not true for polynomials. If you take a low degree polynomial and a high degree polynomial and you add it to itself in fact you just after three times it just goes back to zero, right?

[42:16](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2536s) You just loop. You never get a high degree polynomial by adding a low degree polynomial to itself many times. And so because of this there is some weak relationship between a if you take a small shift and a large shift they are not completely decoupled from each other. Whereas a shift by a low degree, you know, a shift by say T to a low degree and a shift by T to a high degree are basically independent shifts.

[42:44](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2564s) So there is some dependencies between short-range and long-range shifts. Now, I've never figured out how to use this because in this problem, the ratio between these guys is just it's just going to infinity. And it was never clear whether any this property could at all be useful in the limit. That any kind of structure that you know [unclear] just sort of dissipates, all the errors pile up and you have just no persistence in the limit.

[43:17](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2597s) But… All right. I'm feeling like this is the step described here is the essential part of the argument. Everything else is setup. Okay. This is going to be a long process. I can see this is not going to be a one hour single session thing. But… All right.

<a name="t2639"></a>

## From shifted processes to arrays

[43:59](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2639s) So, I think I will just briefly skim through the rest of the paper and then maybe I will ask an AI to summarize this result. Let's have a look at the high level structure of this argument. Okay. So, the first step, yeah, so the system may have positive entropy, but there's a way to remove the positive entropy part. Oh, this is Oh.

[44:28](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2668s) This is Pinsker conjecture. What was the name of this conjecture? Anyway. All right. So, there's some way, okay, to remove all the positive entropy part. All right. Okay. Hopefully, that's independent of the rest of the argument. Then there's some ordered array being created. Yeah, so we're taking shifts. Okay, so we create Yeah, this is actually what I thought was going to happen. Yeah, we're going to create some shifts B1, B2, B3.

[45:14](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2714s) And you're just going to sample a process on some cube. And that creates a process on some box. And that isn't the entire Okay, so you know that lives in some ZN Okay. But then they're going to take some limiting process and it seems like their limit of choice is an ultralimit to create an infinite process where there's infinite many generators. That is actually a fairly standard thing. Okay, All right.

[45:58](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2758s) So, they're going to move from a ℤ-system to something like a $\mathbb{Z}^\omega$-system. All right, yeah. So, that's kind of familiar to me. Yeah, the Host–Kra seminorms for example are constructed by a similar scheme. Except that they get to average a lot. You know, they live more in the world of weak mixing than strong mixing and you get to use the ergodic theorem a lot.

[46:32](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2792s) And so part of what makes this problem so hard is that the most powerful tool in ergodic theory, which is the ergodic theorem, is basically not available because ergodic theorem needs an average. And the whole point of strong mixing is that you don't get the average. You're dealing with the worst case times, not the average case times. Okay. And then there's some abstract notion of an extension. Okay. So… Okay. They have this object.

[47:05](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2825s) This actually reminds me of nilspaces. But yeah, there's it seems like there's a whole Yeah, so there's going to be a whole hierarchy of spaces. Okay. Yeah, the original system X becomes part of a much larger network of systems and this yeah. They so correspond to big parallelepipeds of coins obeying various conditional independence type properties. Okay. Yeah, so there's some axiomatization of these things.

[47:50](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2870s) This looks begins to look like it's going to be sort of the analog of what's called nilspaces, which are the same kind of thing but for a weakly mixing system or for ergodic theory type setups. I the these actually look vaguely similar, but okay. All right. And then there's yeah, some sort of saturation that things are sort of as conditionally independent as possible is as if I recall is kind of the idea.

[48:23](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2903s) And there's kind of a Zorn's lemma type construction to create these saturations. All right. But anyway, this is something which is fairly standard. Okay. So All right, they're creating some massive system. All right, saturated. Okay. And yeah, like there's all these games Yeah, so you have all these random variables of different comes from different faces of like infinite dimensional cubes and things and there's all these ways in which you can condition one set of random variables on another and you get various interesting marginal laws.

[49:15](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=2955s) This ties in with things like regularity [unclear] of hypergraphs. That's like related in combinatorics, but Okay. All right. Now, this is actually this is all this math is adjacent to things that I work in. They're not still not quite exactly my area, so this is not something which I can just read in real time, but this is less alien than I had feared. It's still a little technical though. All right. So, they're building various facts about all these conditional laws.

[50:03](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3003s) All right. They I can't pretend to know exactly what's going on here, but I mean, I think they're just trying to determine to what extent like if you have a whole bunch of observables at different points in time organized by some cube, to what extent can you predict what's happening here based on what's happening at these other locations? That's the kind of question being asked here, I believe.

[50:56](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3056s) It's not clear why I mean, they took all this trouble make zero entropy, but entropy is not showing up yet. This is all this conditional expectations so far. I'm sure the entropy will show up at some point. Probably once you start doing concentration of measure, which is also not showing up yet. Okay. Lots of analysis of conditional expectations. Okay, groups are starting to show up.

[51:38](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3098s) Yeah, so part of the reason yeah, so this whole sort of modern Host–Kra type structure theory, you know, you start creating all these conditional dependencies and then you're supposed to get some cocycles and then you solve some cocycle equations and eventually you realize that you're constructing a group. Sometimes yeah, so there's often hidden group structure in these systems. A good example is that if you have a system which is compact. Okay, so some systems are compact.

[52:12](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3132s) So that means that for every f in, say, L², if you look at the orbit, the orbit is precompact in L². Which is usually not the case, but occasionally it is. A good example of a compact system is if you take a compact group. So, compact group, and you just take T to be a rotation [on the compact abelian group]. Then this I mean all the powers of T will also be translations.

[52:48](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3168s) And because G is compact, this is a compact system. But it turns out that I think it was [Halmos–]von Neumann that every compact system is isomorphic to a translational system by a compact abelian group. Okay, these are called Kronecker systems. And so like even if there wasn't a compact abelian group initially in your system, you can build some. So here there is an abelian unitary group being created somehow.

<a name="t3201"></a>

## Conditional Markov operators and Host–Kra theory

[53:21](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3201s) Polar parts of families. Okay, 22. I guess this is where skipping things begins to Conditional Markov operators. Why would they Weird. Okay, so there are various Markov operators coming from taking conditional expectations. And those are just like contractions or something. And oh, but they're not probably not even self-adjoint. So they're taking polar decompositions of those operators into a self, you know, every bounded operator can be written as a self-adjoint operator times a unitary operator, okay?

[54:10](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3250s) And just like every complex number can be written as a in polar form as a magnitude and a phase. There is a polar decomposition for operators which maybe they need to be well, bounded at least, but maybe some other hypothesis on the Hilbert space. But so somehow these unitary parts are interesting for this argument. So this way Markov operators, they take the polar parts and that gives them some unitary matrices. And they happen to commute apparently. So somehow an abelian group has been created out of almost nowhere.

[54:54](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3294s) Okay, that is unusual. I mean, having abelian groups show up happens. I mean, the way Host–Kra theory works is that you construct a tower of extensions of a system. So there's this Kronecker factor at the bottom which I just mentioned. Okay, so every system has a special Kronecker system in it, Kronecker factor, Kronecker eigenfunctions. And it's sort of the maximum… They come from correlations on line segments. And then there's a two step or maybe parallelograms.

[55:32](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3332s) Okay, and then there's one which is associated to parallelepipeds. Let's call the system. And then there's one comes to high-dimensional things and they all extend to each other. And there's this general theory of Mackey that tells you that each one of these guys, like this guy is going to be if this guy is X, this guy is a cocycle.

[55:57](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3357s) You know, there's some group cocycle extension which where and this guy is up to some inverse limit or something you see. It's a group extension of the previous guy, but then there's this trick of Furstenberg and Weiss using these sort of Rubik's cube type moves on this parallelepiped that you can actually make this abelian and there's actually an abelian cocycle, which is an important step in Host–Kra theory.

[56:25](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3385s) So possibly all this stuff is basically Host–Kra theory without using the ergodic theorem and without… Like they manage to avoid averaging. There's almost no averaging in time going on here. Which is what you need for Host–Kra theory. Or you at least need the ability to create invariant factors. But so there's no invariant factors here either. Okay. So there's some sort of strong mix strong form of Host–Kra theory slash nilspace theory.

[57:06](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3426s) All right. Completeness of the exact functions. Exact function exact? I wonder what if that's exact in the sense of cocycles. All right. This looks vaguely like a cocycle equation. Okay. I'm curious what exact means in this context. There's a notion of I mean it's in geometry you have closed forms and exact forms. Yeah. Exactness, I mean you have exact cocycles but they're normally called coboundaries. Right, whatever. This is it's an interesting choice of word.

[57:57](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3477s) Okay. All right. There's quite a lot going on here. This sort of it reminds me of many other I've read I think most famously Host and Kra's paper on the structure of measure-preserving systems. There's a lot of theory of how functions of different cubes relate to each other. All right. And it takes a while to unpack.

[59:01](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3541s) Okay. Quite a lot of structure theory going on here. All right. I'm going to skip a lot of this. I want to see the next section of how all this theory is used.

<a name="t3600"></a>

## Where one-dimensional time enters

[1:00:00](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3600s) Okay, in particular, I'm curious how the one-dimensional [nature of] time is in fact used here. All right. This looks sort of [unclear] theorem or something that there's some characters. There's some characters coming from a countable abelian group that's somehow in the system. And there is some that looks like an ergodic theorem.

[1:01:28](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3688s) Okay. So this is a proposition. Okay. It's specific to one-dimensional orbits. Right. Okay. So the next few sections [show] how to prove this theorem. An orbit is either dissociated in which case you use entropy arguments. And if you're mixing, then you can handle non-dissocia… Okay. That's vaguely a structure [versus randomness] dichotomy argument but…

[1:02:32](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3752s) Okay. So this is something that looks independent of all the previous structural theory. It's some All right. It's some twisted ergodic theorem twisted by characters which is specific to one dimension. So this may be where one-dimensionality is used. Okay, let's just skip ahead to the No, then the Okay, the final proof is just putting it all together. Okay, if it fails, you normalize things to zero entropy and then you've got you create all these higher-dimensional sated extensions and you all this stuff.

[1:03:31](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3811s) Okay. All right. So at very high level, all the structure theory creates some new observables in this very saturated extension which have some positive mean. Whereas this other… Okay, so this is probably something that is this construction is sort of available in all dimensions, but in one dimension, there is this other ergodic theorem that tells you that these types of averages actually tend to zero. That's the contradiction.

[1:04:24](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3864s) So that appears to be the basic scheme. Okay, but there's a lot of stuff in both… Okay, so it seems like the two parts are at least independent. This is a shorter step and probably if I were to continue reading this, I would understand section six first because that seems self-contained. Yeah, just looking at this it also looks like the type of mathematics I'm familiar with. There's this there's some concentration of measure here.

[1:05:06](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3906s) There's yeah, some entropy just a little bit of additive combinatorics maybe. Okay. Oh, Kronecker's theorem comes up. Nice. Okay. Probably once one understands this theorem, then one would understand Yeah, so that is what tells you what kind of functions you know go to zero in one dimension. And then your objective is to get enough structural information about your system that you can actually build the functions that have the properties needed for this proposition.

[1:05:57](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3957s) Yeah, that's probably the order in which it's going to be easier to understand this because otherwise, you know, going through the previous three or four sections, you're just building all this theory and you don't know where you're going. All right. So that's kind of a that would be a road map for how to understand this. Okay, so at this point, I think I'm going to switch to an AI.

<a name="t3980"></a>

## Comparing readings of the proof

[1:06:20](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=3980s) Where is my AI? So I upload this paper, pick any of these models. Just today, I think I'll pick this Nemotron just for the sake of variety. All right. Okay. I don't even know what does with this.

[1:08:15](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4095s) I haven't played too much with all the different models, but they do seem to have slightly different personalities. Like Kimi and DeepSeek for example, they seem to have been distilled a lot from Claude. I can tell that talking to them feels a lot like talking to Claude. But I believe Nemotron was produced differently, so it may have a different kind of look and feel. And I well, we'll see. That's a show of thought process rather than just I'm going to wait for it.

[1:09:56](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4196s) I think it's while I'm waiting, I'll go back and look at the paper a bit more. See what else is going on in this paper. Okay, not much more after this. So, okay. So it also works for non-invertible flows. Okay, that's not so surprising. There's a standard reduction from non-invertible transformations to invertible transformations.

[1:10:32](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4232s) Oh, it also works for real times rather than [unclear] times. Okay, those are fairly standard. Also, actually it wasn't the extension wasn't exactly what I thought it was. Okay, no, yeah. So these are two kind of standard variants. There's my student Tim's paper. Okay.

[1:11:24](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4284s) Okay, now this paper also benefit from worked examples. Particularly, I think the structure theory probably works for all groups, not just the integers. I didn't see anything here where the fact that the underlying group was integers was at all relevant. In particular, the existing counterexamples in other groups, you could put them into this machinery and working out what happens there would be instructive. One could get AI to do that perhaps.

[1:12:15](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4335s) Anyway, we'll see if Wow, okay. Let me just pause the recording to see until this is done. There's no point just sort of having filling this with dead space. No, that's not the right Well, unfortunately, well, unfortunately, it timed out. So I'm not sure whether that's a server issue or not. No, let's try So, I'm just going to try another model and see if see that works and go…

[1:13:25](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4405s) It's interesting where that Mistral immediately zeroed in on six. A time skip. Okay. So, it took about three minutes. But let's see. All right. What did I do? Okay. So, there's a All right. So, the first step is Okay. Good the reduction. Okay. So, probably there's some way to extract out a [Pinsker] algebra or something to squeeze all the entropy out of the system. Okay. And then there's a bunch of shifts all separated from each other such that and there's some observables where the correlation is bounded from zero.

[1:14:21](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4461s) Okay. Then yeah, you take some limit. Ultra limits are useful because they work even when the limits don't converge in a classical sense. So, it's very convenient to use ultralimit constructions in ergodic theory because you don't have to stop and pause and prove convergence to justify the existence. You pay in other ways. That you can lose some shift invariance for instance. But… Okay. Yeah. Austin's Okay.

[1:15:16](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4516s) Taking polar parts of conditional Markov operators gives you these abelian unitary groups which that's probably was generating the characters that's going to show up later. Okay. Yeah, so apparently any zero-entropy process Yeah, I think this will become clearer when I actually understand the proof of Proposition 6.1. But yeah, they are identifying specific locations in that proof where… Okay, so it's somehow important that the shifts are ordered.

[1:16:16](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4576s) Yeah, this I don't understand exactly why yet. And it's somehow important that they coalesce into a single one-dimensional progression rather than a higher-dimensional progression, apparently. It could be it seems to be some tradeoff between entropy. If there's an entropy loss, but the loss is zero entropy so you lose little o of the number of sites you have, but I'm guessing what's going on is it's like when you take iterated subsets in one dimension. The cardinality eventually only grows linearly rather than quadratically or any higher power.

[1:17:01](https://www.youtube.com/watch?v=t1E8AyvHLdI&t=4621s) And that becomes important. Yeah, so specific entropy bounds, there's going to be some competition that somehow you only win in one dimension. Okay. Yeah, so this will have to take multiple readings to digest properly. But I think I have an initial roadmap. In particular, what I know now is I need to understand this Proposition 6.1. That's going to be the key, I think. Okay, but I think I will stop here. Thank you for listening.

---

[Series index](README.md) · [Original captions](raw/part-01.txt) · [Part II →](part-02.md)

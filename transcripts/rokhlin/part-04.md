# Part IV — Conditional independence and the operator square

Terence Tao’s *Reading the solution to Rokhlin’s problem on strong mixing*  
[Watch on YouTube](https://www.youtube.com/watch?v=n63wR7typW0) · 1:02:05 · 27 December 2026

[← Part III](part-03.md) · [Series index](README.md) · [Original captions](raw/part-04.txt)

> Edited from YouTube’s English auto-captions. The topic headings are editorial. Brackets mark supplied or uncertain wording. Use the timestamps to check the audio and on-screen mathematics.

> **A note on array height.** Tao later clarified in the [Part III description](https://www.youtube.com/watch?v=R1G8csiOboc) that the full proof constructs arrays of arbitrary height to obtain saturation. Only then can it truncate to height two. The simplified argument assumes saturation at the outset.

## In this reading

- [00:02 · The simplified case and its assumptions](#t2)
- [05:00 · A process, a triple and a grid](#t300)
- [12:34 · The saturation axiom and conditional expectation](#t754)
- [21:40 · A version of Bayes’ theorem](#t1300)
- [27:56 · Specializing the lemma to three coordinates](#t1676)
- [33:58 · Freezing a row and testing independence](#t2038)
- [44:13 · The Sudoku analogy](#t2653)
- [47:48 · The operator square and active spaces](#t2868)
- [53:11 · Row and column Markov operators](#t3191)
- [1:00:07 · What remains to be read](#t3607)

<a name="t2"></a>

## The simplified case and its assumptions

[00:02](https://www.youtube.com/watch?v=n63wR7typW0&t=2s) Okay, welcome back to the fourth session of my reading of the proof of Rokhlin's conjecture. So just to recap where we're at after the previous three readings. So we had reduced things to understanding Proposition 5.5. So just to show you that again, hang on a sec. 5.5 says that if you have a counterexample to Rokhlin's conjecture, Rokhlin's problem, then you can build something called a saturated array object which has some quasi-characters on it, projective characters, and you have some observable f which obeys a certain correlation with these characters shifted by a mysterious automorphism.

[00:52](https://www.youtube.com/watch?v=n63wR7typW0&t=52s) And so in I think the second reading we saw how this proposition solves the problem. Now the saturated array object is… Well, the object also has zero entropy, which is important to get the contradiction. Okay, so in the previous third session, we explained where the zero entropy comes from, that's by restricting to the tail algebra, projecting to the tail algebra.

[01:17](https://www.youtube.com/watch?v=n63wR7typW0&t=77s) And the saturated array object is coming from this sort of structure theorem, that is essentially due to Austin, that so, first of all, by taking very large shifts, and taking an ultralimit, you can create this thing called an array, which is not just one process but, also a line of processes and then a grid of processes in higher and higher dimensions obeying various independence properties.

[01:50](https://www.youtube.com/watch?v=n63wR7typW0&t=110s) So you start with an initial array which doesn't necessarily have the saturation property, but there is a way to extend it in a technical [sense] by adding parameters that makes it saturated and saturation is a technical think of it as a conditional independence property. It is the analog of hypergraph regularity in graph theory. Okay, so that's the setup, but it's complicated for various reasons.

[02:17](https://www.youtube.com/watch?v=n63wR7typW0&t=137s) This paper is trying to handle mixing of all orders k, but already I think k = 3 captures almost all the main ideas, so it'll be nice to restrict to k = 3. As it turns out, you don't need all the arrays. You just actually need the first three, the zero-dimensional, one-dimensional, and two-dimensional arrays. I checked with an AI, those are the only arrays that are actually used in the proof.

[02:43](https://www.youtube.com/watch?v=n63wR7typW0&t=163s) And these parameters cause all kinds of bookkeeping issues. And so I asked an AI to simplify the paper in several directions. Maybe I'll show you the prompt. I'm also going to share the actual chat itself if you want to look at it directly. I'm sorry, I should have actually activated. Yeah, so to save on compute, Open Math OS by default it kind of sleeps until you activate it.

[03:21](https://www.youtube.com/watch?v=n63wR7typW0&t=201s) But anyway, what I asked it to do was to condense the paper just the portion that I still haven't digested yet, restricting to k = 3, restricting arrays to only be at most two-dimensional. And assuming that your initial array is already saturated. So there's no need to introduce parameters. This eliminates a lot of extra notation and certain technical issues like measurability in the parameters and things like that.

[03:50](https://www.youtube.com/watch?v=n63wR7typW0&t=230s) All right, maybe it's not so important to show you the… You can view the prompt separately. It's taking a while to reopen. So why don't I just instead go to the condensed paper. So this is what the AI produced for me. Yeah, so a special case of the argument. But cross-referenced to the original argument. So I said k is now three, so this index set I that shows up all the time is just one, two, three.

[04:33](https://www.youtube.com/watch?v=n63wR7typW0&t=273s) We only need arrays up to order two. And we assume saturation. Okay, so this condenses things to about 14 pages. So at our current rate, that's maybe three sessions to understand. Hopefully less because I have read a bit of this, so I know a lot of what's going on. Also, I'm hoping this paper will be faster to read than the original paper because of all the simplifications.

<a name="t300"></a>

## A process, a triple and a grid

[05:00](https://www.youtube.com/watch?v=n63wR7typW0&t=300s) All right. So what is the setup? All right, so we have a process basically X, okay, which comes with some law μ. And then we have a triple process, three copies of X, [on] $X^I$, but coupled in a certain way and the coordinates will be called X₁, X₂, and X₃. And then you have a grid. Okay, and yeah, so x₁₁, x₁₂ and so forth. Okay. And they all come with shifts.

[05:39](https://www.youtube.com/watch?v=n63wR7typW0&t=339s) Okay, so they're all processes, so they all have a you know, so you can expand them as a process of, you know, coins being flipped or something. Yeah. Okay, and these are three processes and these are nine processes. Okay. So all the processes are stationary. So things look the same at every time period. That's the invariance. The marginals, okay, so these three processes have the law of X. So they're just three copies of X but coupled in a special way.

[06:11](https://www.youtube.com/watch?v=n63wR7typW0&t=371s) Similarly, you fix either a row or column of the grid, you get back the triple here. Okay, so they're all compatible in certain obvious ways. We assume pairwise independence at the first level. So X₁, any observable from say the first process and any observable from the second process are independent. But there is a coupling at the triple level. That there is some function f₁ of the first observable first coordinate, some function of the second coordinate and some function of the third coordinate where there is a non-trivial coupling.

[06:49](https://www.youtube.com/watch?v=n63wR7typW0&t=409s) Okay, so that is our first three axioms. So that those you get from construction. But then, to simplify the argument, we're going to make some more assumptions. Okay, yeah, so even though I'm not extending my system with parameters, it turns out for the definition of saturation, I still need a notion of extension. But it will only appear somewhat briefly. So an extension is where you flip some more coins and you extend the system to some Y and the additional coins that you flip will be called U.

[07:30](https://www.youtube.com/watch?v=n63wR7typW0&t=450s) So the parameter space. And okay, we're only needing level one extension, so we're only going to extend to the line level. We don't need to extend to the grid. Okay. So these guys are still processes. They still come with a shift which is now called S instead of T. But it's still just time shift. There are maps. I don't think the well, okay. Right, θ and u.

[08:03](https://www.youtube.com/watch?v=n63wR7typW0&t=483s) They push forward. Yeah, so this [law] of augmented processes extends the previous process, the previous X process. That is what this law says. Yeah, so as I mentioned in the previous recording that the language used here is bilingual. It's sort of a Spanglish sort of mix of probability theory and ergodic theory which if you're new to either of them, it's a little bit hard and confusing, but eventually you kind of work out how to be bilingual.

[08:49](https://www.youtube.com/watch?v=n63wR7typW0&t=529s) Okay. Fixing any axis Yeah, okay. So the law here is m₁ and the law here is called m₀. I think just to remind you, the law here is μ. This was ρ₁ and ρ₂. Okay. The marginals are compatible. Yes, so each of the three copies here have the same law as Y itself. Yeah, the parameters are independent of the original process. So you're flipping some independent coins from your original coins to build this process.

[09:21](https://www.youtube.com/watch?v=n63wR7typW0&t=561s) Okay. And then this is maybe an important axiom. How many are there? This is the last axiom. Yeah, okay. Conditional on the parameters, so if you fix the new coins, any two distinct coordinates are independent. Yeah, okay. So you have pairwise independence of the extension, but only after you fix the coins. Okay, yeah, so the coins may be somehow shared among these three copies here.

[09:54](https://www.youtube.com/watch?v=n63wR7typW0&t=594s) But once you fix the values of these coins, you have conditional independence. Okay, fine. And that's what this says here. And but also the behavior of say the second entry here depends only on yeah, $Y^I$ is going to project to both $X^I$ and $U^I$. Yeah, so this is the usual projection and this is the standard factor.

[10:28](https://www.youtube.com/watch?v=n63wR7typW0&t=628s) So, there's also a triple copy of the coins. So, that's you actually flipping three copies of the coins and these could be coupled as well. In fact, I remember in the full paper, there was a whole section devoted to sort of the structure of the parameter coupling. But this will be almost irrelevant in this simplified version. Right. So the behavior of the second coin depends only on the second coin here.

[10:58](https://www.youtube.com/watch?v=n63wR7typW0&t=658s) So whatever coins are being flipped here and here do not affect the law of over here. But if you freeze all these coins on all three of these coins, then you get pairwise independence. Okay, so there's some technical independence assumptions, conditional independence assumptions which that's so this is what we call a level one extension because we are not trying to build anything beyond that. So that simplifies the axioms.

[11:24](https://www.youtube.com/watch?v=n63wR7typW0&t=684s) The corresponding axioms are just to show you what it looks like in the original Yeah, so in the original definition of saturation, you're creating quite complicated so for every dimension, there are these sort of slice algebras so this is an algebra generated by parameters and algebra generated by everything excluding one column and things like that. And Yeah, so the sorry, that's the notion of saturation. We do we have to find an extension here.

[11:58](https://www.youtube.com/watch?v=n63wR7typW0&t=718s) So the notion of extension yeah, it has okay, it's not that much worse than what I said, but the fact that we are concretely restricting N to be one and so forth, it does make [it] a bit more concrete and a little bit easier to follow, at least to me. Okay. So this is an extension. Yeah, so X itself is an extension of itself in the trivial sense where there's no parameters, but you could add parameters. Okay.

<a name="t754"></a>

## The saturation axiom and conditional expectation

[12:34](https://www.youtube.com/watch?v=n63wR7typW0&t=754s) All right. So now here is the saturation axiom. All right. Yes, so if you have an extension, so I've got on the one hand this Y which is X plus some additional coins, and then I've got this line. Then I've got various σ-algebras. P′₁, that's a σ-algebra coming from the coins in $U^I$. Okay, so yeah. Okay, so that's all the coins on this line. O′₁,ⱼ, yeah, okay.

[13:20](https://www.youtube.com/watch?v=n63wR7typW0&t=800s) So Y has got three coordinates, Y₁, Y₂, Y₃. If I take for example j = 2, O′₁,₂ is all the observables coming from the other coin, the other processes. So O′₁,₂ So if you're interested in studying the second process on this line, O′₁,₂ is all the information you could extract from the other two processes in this line. And so a lot of what's going to happen is we really need to understand how these three processes, which are not completely independent, they're only pairwise independent, in fact only pairwise conditionally independent, how they talk to each other.

[13:59](https://www.youtube.com/watch?v=n63wR7typW0&t=839s) So this will be a relevant σ-algebra. And then G′₁,ⱼ is the combination of this and this. So G′₁,ⱼ is all the information you can extract from the two sister processes on this line and all the coins. Like the sort of three parameter coins that you're also tracking. Okay. So those are relevant σ-algebras and the saturation assumption, which we only need at level one.

[14:27](https://www.youtube.com/watch?v=n63wR7typW0&t=867s) Saturation is defined at all levels of this hierarchy, but the AI has analyzed the proof and we actually only need saturation at the first level. So that simplifies the notation a bit. Okay. So the hypothesis is that any extension, no extension increases an energy in a certain sense. So if you have an observable in $X^I$. So $X^I$ is a triple of the original processes and you have some observable relating to these three laws called F.

[14:59](https://www.youtube.com/watch?v=n63wR7typW0&t=899s) And you pick one of these… D is one of these σ-algebras. So let's say this one. Okay, so I'll just arbitrarily call this D. Okay. And θ, if I recall, θ is the extension map. Okay, so θ is not doing too much. So you can take the expectation of F with respect to D. So F is some observable of the three X processes.

[15:32](https://www.youtube.com/watch?v=n63wR7typW0&t=932s) If I fix two, if I fix these two pieces of data, so if I measure what Y is doing at the first and third process, that partially constrains F, but it doesn't completely determine F because F also depends on the second process, which we are not directly observing. But this set of measurements gives you an approximation to this observable. So you can take the conditional expectation of F with respect to the σ-algebra and that just measures your best guess as to what F is based on this information.

[16:05](https://www.youtube.com/watch?v=n63wR7typW0&t=965s) I'm sorry. This is O… This is D′ actually. D itself would just be the thing on the X level. Okay, so in this example, D is just the measurements of X at the first and third levels and D′ is what you observe. It's a bigger σ-algebra coming from observing Y₁ and Y₃ and not just X₁ and X₃. So the right hand side here is what you know, what is your best guess for F given measurements of X₁ and X₃?

[16:42](https://www.youtube.com/watch?v=n63wR7typW0&t=1002s) And on the left hand side is your best guess for F, well now lifted up to Y, given the you know, the information about Y₁ and Y₃. Okay, so you flip some coins, you create some more data and the question is does this data give you more information about your function? So I think what you get for free by Pythagoras's theorem is that the energy of this guy is bigger.

[17:12](https://www.youtube.com/watch?v=n63wR7typW0&t=1032s) Okay, so you know, or maybe yeah, you know, D′ is a bigger σ-algebra than D, so you're projecting to a larger space and so the energy will increase. But what we what we're saying here is that this extra partitioning, these extra coins do not give any additional information. And so this, as I said, is analogous to graph regularity. Okay, so when you have a graph with some edges, you can take some partition.

[17:45](https://www.youtube.com/watch?v=n63wR7typW0&t=1065s) Oh, I should sorry, I should have full-screened this. Sorry about that. You know, you can take some partition of your vertices. And this partitioning corresponds to kind of this additional σ-algebra D. And so the original graph corresponds to F. And projecting F to D, the analog in the graph theory world is just replacing on each cell on each pair of cells the graph with just the edge density on that graph.

[18:19](https://www.youtube.com/watch?v=n63wR7typW0&t=1099s) So you can sort of compute all the edge densities between pairs and that's the analog of this $\mathbb E[F\mid D]$ object. And this D′ corresponds to a refinement of your previous partition where you add some more cells to your partition. Actually yeah. Okay. And what saturation is saying is that this extra partition doesn't really change the edge densities.

[18:49](https://www.youtube.com/watch?v=n63wR7typW0&t=1129s) That even after you refine, the edge densities stay more or less the same, which is basically an assertion that all the pairs between these cells are pseudorandom in the graph theory sense. Okay, so saturation is the analog of graph regularity. So those of you who know graph theory, hopefully you will find that helpful as an analogy. This whole subject, by the way, is so this is a massive Rosetta Stone between sort of ergodic theory, combinatorics, model theory actually, strangely enough.

[19:22](https://www.youtube.com/watch?v=n63wR7typW0&t=1162s) And well, different types of combinatorics. So graph theory, but also additive combinatorics. Okay, and there's all these wonderful connections between them. Also measure theory. Okay, and as I said before, stationary processes, well, I mean stationary processes are almost the same thing as ergodic theory anyway. Okay, but there's all these languages in different mathematics and they all have they have these very tight analogs.

[19:57](https://www.youtube.com/watch?v=n63wR7typW0&t=1197s) And you know, in particular, there's this whole structure versus randomness dichotomy which is present in all in it just permeates the entire field. It's one of my favorite phenomena to study in all of mathematics actually. So there's some beautiful connections. I've written about this in many other places. Yufei Zhao also has a nice book connecting at least these two. Well yeah, all these edges have interesting connections.

[20:26](https://www.youtube.com/watch?v=n63wR7typW0&t=1226s) But okay, that's well, that's multiple blog posts at least. And I've written about many of these connections on my blog. Okay, saturation is kind of this randomness type regularity type property. Yeah, so in the paper there's this sort of regularity lemma type thing which works very hard to build such a saturated extension. But we're going to assume that you're saturated to begin with.

[21:02](https://www.youtube.com/watch?v=n63wR7typW0&t=1262s) So, that's like saying that the initial partition D is the trivial partition that your graph was already pseudorandom. You didn't need to regularize it. It was already regular. Okay. So, that is the setup. Now how much okay, so I've got how much 12 pages. Okay, that's not so bad. All right. So, I managed to get up to what? Page halfway through page three. All right. Making progress.

<a name="t1300"></a>

## A version of Bayes’ theorem

[21:40](https://www.youtube.com/watch?v=n63wR7typW0&t=1300s) Okay. Oh, yeah. So, this is going to be a technical lemma. All right. I've already read a little bit through this. This is a fancy version of Bayes’ theorem. It's not obvious that's what it is. You know, Bayes’ theorem says, you know, you want to compute the probability of one event given another. It relates to this times some ratio, right? Okay. There's some formula representing conditional expectations in terms of each other.

[22:18](https://www.youtube.com/watch?v=n63wR7typW0&t=1338s) And yeah, this is a Bayes-type theorem. So, I'll just go through it. Okay, so you take some random variables which annoyingly they call random elements, so that threw me for a while because it's non-standard terminology, but I think in some texts random variables are restricted to only be real-valued, but so anything which is like a random point or a random something else, some books don't call random variables, they call other things. To me, they're all random variables. But okay, take some random variables. And suppose you have some dependencies.

[22:53](https://www.youtube.com/watch?v=n63wR7typW0&t=1373s) Okay, so it's useful to draw a causality diagram here. So you've got a random variable E. There's some derived observables which are deterministically generated by some functions eⱼ. And then there's also some auxiliary observables Oⱼ. So this is an abstract lemma. We'll see what these E's and B's can apply to later. And so Eⱼ and Oⱼ, there's another deterministic function that generates Aⱼ. And then there's some auxiliary variable B. Okay. So we have this collection of random variables. We are assuming that the Oⱼ’s have a certain product law.

[23:41](https://www.youtube.com/watch?v=n63wR7typW0&t=1421s) Yeah, so if you fix the Es, so the Es do not determine Oⱼ deterministically, but they come with a kernel. And the kernel is a tensor product of these observables Kⱼ of these distributions Kⱼ. You know, so let's say things are discrete so that I don't need to worry about, you know, measure theory issues. You know, so if I want to know like are the Oⱼ’s equal to little oⱼ for all j given that E is e say.

[24:19](https://www.youtube.com/watch?v=n63wR7typW0&t=1459s) What this is saying is that this probability is the product over all j of this kernel where you take the derived observable and you take the j-th coordinate. Yeah. So once you fix this, the various Oⱼ’s here become independent with a law which is… And the law of the j-th component of this, the j-th row Oⱼ depends only on the j-th component of E. Okay, so that's one of the assumptions.

[24:59](https://www.youtube.com/watch?v=n63wR7typW0&t=1499s) And then the other assumption is that once you fix the E's and the O's, you can then compute B not deterministically but probabilistically by a law L. Okay, so if you want to spell it out, if you want to know the probability that this derived observable B, sorry, this final observable B is equal to some little b given that E is something and all the Oⱼ’s are something else, then this will be L [evaluated at] e.

[25:38](https://www.youtube.com/watch?v=n63wR7typW0&t=1538s) And then all the A's, but the A's are derived from all the data. Okay, so that is aⱼ(eⱼ(E), Oⱼ), and then b. Okay. So these two… Okay, so this gives you basically the entire distribution of the variables. Well, you still need to specify the distribution of E, which is not given. But once you know what E is, the once you know the law of E, that gives you the law of Eⱼ.

[26:15](https://www.youtube.com/watch?v=n63wR7typW0&t=1575s) You got this kernel that gives you the law of Oⱼ, Aⱼ, and this tells you everything. But now you want to do a Bayes thing and sort of flip the conditioning. So now what you're interested in is kind of the opposite expectation. Like suppose you've already observed the outcome B and you know a lot of these hidden variables, what is the law of Oⱼ?

[26:45](https://www.youtube.com/watch?v=n63wR7typW0&t=1605s) And there is a formula for it. So the formula so this is also a tensor product. And the tensor product is given by the law of the tensor product will be the conditional laws of Oⱼ given Eⱼ and Aⱼ. So the proof is not super hard. You just sort of write down the complete law of all these random variables given E. Yeah, so there's an unknown law of E, but it so that just has some law.

[27:14](https://www.youtube.com/watch?v=n63wR7typW0&t=1634s) And you can just write the joint distribution of everybody in terms of all this data and you just write it out and then you condition again. So this is a short computation which I will skip. Okay. So that is a Bayes’ theorem type lemma. Okay. It's another computation. I'm debating whether to go through the lemmas one by one or to try to jump ahead to something interesting. I think it is actually useful to go through the first few lemmas because it will familiarize me with the notation which I think I need.

<a name="t1676"></a>

## Specializing the lemma to three coordinates

[27:56](https://www.youtube.com/watch?v=n63wR7typW0&t=1676s) Okay. So take a subset of {1, 2, 3} of size at most one. Yeah, so the reason why this looks a bit strange is that it's specializing it's so it's specializing from Lemma 3.4. So you know, so the original lemma that we had simplifying here, you've got a subset of I of size at most k − 2, but now k is 3 and so the AI has simplified the paper to just so k − 2 has become one.

[28:31](https://www.youtube.com/watch?v=n63wR7typW0&t=1711s) Okay, so there's just lots of little tiny simplifications that I've requested just to make the reading a bit easier for me. So, R just think of as, you know, for example, R could be maybe just a singleton {2}, okay? And pick a to be something else. Let's say a = 3. Okay. Then you can build an extension. Okay. So, this is a device to create extensions. And the reason we want to create extensions is to apply this saturation hypothesis.

[29:00](https://www.youtube.com/watch?v=n63wR7typW0&t=1740s) So we will make an extension. By hypothesis, the extension does not add any new information to your observables and that will give us I think some conditional some new conditional independence properties which will be useful for doing counting later. Okay, so then you can build an extension. So, starting from X. Okay, so Okay, we want to build an extension Y which would itself come with a triple.

[29:35](https://www.youtube.com/watch?v=n63wR7typW0&t=1775s) I think for this problem we for this task we do not I mean there is also a grid which I think is not relevant currently, but we'll see. Actually, it may be relevant actually because I see ρ₂ showing up. Yeah, so Y itself, so this new process Y is a triple. And it'll be given the law.

[30:04](https://www.youtube.com/watch?v=n63wR7typW0&t=1804s) Okay, so basically we are promoting or demoting, if you wish, the level one process in this hierarchy to be the… So the level one process for X is going to become the level zero process for Y. The observable θ. Okay, so the projection is the a-th coordinate. So I'm going to make that a = 3 here. Okay, so X itself is just one of the components. All right. So, $Y^I$ is a row of rows or column of columns, I guess, the way I've done it here.

[30:49](https://www.youtube.com/watch?v=n63wR7typW0&t=1849s) And that's going to come from yeah, that's going to be given the law of this grid. So, I'm just going to repackage this grid as a column of columns. That's this thing here. Okay. And there's some indexing all right, which I'm not going to care about. And then my parameters okay. So, the parameters will just be the okay, U is going to be In this case, U is another copy of X. And it's going to be the other variable.

[31:23](https://www.youtube.com/watch?v=n63wR7typW0&t=1883s) Okay. So, this is an extension of the original system where you introduce this parameter and some other stuff. But yeah, I mean Y is not the direct product of U and X. Y just has to have U and X as factors. And they have to be independent. That was one of the hypotheses, but the strong mixing hypothesis does give independence.

[31:47](https://www.youtube.com/watch?v=n63wR7typW0&t=1907s) There's some other Okay. So, you have to verify the other axioms of Okay. Yeah. So stationarity, that's pretty clear. Okay, compatibility and independence. Yeah, so maybe E3 is maybe the most interesting. So, what was Yeah. So, E3 says that once you condition on the parameters, any two components of these guys are independent.

[32:27](https://www.youtube.com/watch?v=n63wR7typW0&t=1947s) So, Right. So, $Y^I$ will also project down to $U^I$. So that so it takes every second element here and that creates some I think here it was projects down to $X^I$. Okay, so what we are saying is something like if you condition these three elements to be fixed, then any pair of these columns are independent. I think that's roughly what we're asking here. Okay, conditional on the parent. Yeah, so that's like if you condition on this row to be fixed, then any two columns are independent.

[33:22](https://www.youtube.com/watch?v=n63wR7typW0&t=2002s) That's Okay. And that apparently is a calculation involving this Bayes’ theorem lemma. I did notice that you started with this sort of product structure and the new law that comes out of this calculation is still a product structure. So if you start with this conditionally independent structure, you also get conditional independence here. So that seems to be what's happening here. So that is some Bayes’ theorem type calculation. Okay, so I will skip that. Okay.

<a name="t2038"></a>

## Freezing a row and testing independence

[33:58](https://www.youtube.com/watch?v=n63wR7typW0&t=2038s) Right, so we get this type of independence. Yes, so maybe just to sort of anticipate something like ahead. So there's going to be many statements of the form you got some grid of, you know, like nine points and you fix some of your observables, you know, you fix some observables and then you look at some other observables.

[34:23](https://www.youtube.com/watch?v=n63wR7typW0&t=2063s) And we're going to we will frequently talk about conditional independence of two sets of observables given that a third is frozen. This type of statement is it shows up a lot in the subsequent proofs and this is the first instance that we see where if you freeze a row, two columns are independent. So just to anticipate the type of things that are going on.

[34:45](https://www.youtube.com/watch?v=n63wR7typW0&t=2085s) So from the Ledrappier examples, the way you should think about this grid is that you've got these nine variables and maybe they live in some group, some additive group. And there's going to be constraints between triples of these variables. So the typical kind of constraint that you might see is that it's sort of a magic square type constraint that every row sums to zero or some other constant. And every column sums to zero.

[35:25](https://www.youtube.com/watch?v=n63wR7typW0&t=2125s) So if you take a Ledrappier example and you fold it into this array, that's the type of constraints you get. You get these random variables which are trying to be as independent as possible except that their rows and columns have to sum to zero. And so as a consequence, like it sort of pairs, you know, you know, like you take a pair of columns, you know, you know, individually this column sums to zero, this column sums to zero, but the row sums don't give you any information, any correlation between these two columns.

[35:51](https://www.youtube.com/watch?v=n63wR7typW0&t=2151s) So any pair of columns is independent, but the triple of columns has a dependency. But you know, if for example you freeze the values here, it's still the case that the two columns remain independent even after revealing for example the value of this third number here. So on the other hand, you know, if I were to freeze these two values down here, that would create a coupling between these two columns because freezing these two values because of the column sum condition that would also freeze this guy.

[36:28](https://www.youtube.com/watch?v=n63wR7typW0&t=2188s) And then because of the row sum condition, that guy will start constraining these two here. So it's not everything is independent of everything else, but there are some conditional dependencies that are present. And so large part of the argument here is just extracting out all the conditional independence properties that are available. And so we have sort of located one of them. Yeah, so one of them is that you freeze a row, then the columns still remain pairwise independent.

[37:06](https://www.youtube.com/watch?v=n63wR7typW0&t=2226s) Okay. All right. So that's a construction. So that gives you an extension. And I think the next proposition is going to use that plus saturation. Yeah, that okay. So that's going to give us some conditional independence properties. Okay. So they call it square locality. Okay. So if you have a grid here, so going back to the original grid, $X^{I\times I}$.

[37:33](https://www.youtube.com/watch?v=n63wR7typW0&t=2253s) Okay. So various properties any two columns are independent, but also you get that any two rows are independent. Which was not initially the case. Yeah, so these arrays initially you only had column-wise independence, but apparently saturation also gets you row independence, which is nice. And then this (L2) is what I said already, that once you freeze one row, any two columns remain independent.

[38:07](https://www.youtube.com/watch?v=n63wR7typW0&t=2287s) Oh, and also the law of the [individual] column depends only on this entry here. So yeah, to continue my previous example, knowing the value over here constrains the sum here. So this freezing this guy does change the law of this column here. But the other two components of this row are not relevant. Knowing these additional entries does not alter this distribution any further.

[38:38](https://www.youtube.com/watch?v=n63wR7typW0&t=2318s) Okay, now what's going on here? So given any a and c, so let's just pick a = 2, c = 3 just for the sake of argument. And any j₀, okay? I don't know, j [unclear]. Okay. And any bounded observable F of just one process. Okay, so if you take F($x_{a,j_0}$), so for me that is this guy here. Okay, so if I observe some make a measurement of this process given this data.

[39:18](https://www.youtube.com/watch?v=n63wR7typW0&t=2358s) Okay, so x, row c and every column other than j₀. So this data, if I make these measurements and I observe this variable, that's the same… That's the same as a one-dimensional. So this is a two-dimensional measurement and that's the same as one-dimensional measurement of this where you condition on all the X's. That's strange.

[40:36](https://www.youtube.com/watch?v=n63wR7typW0&t=2436s) I might be misreading this cuz this doesn't conform to my intuition. Freeze [unclear] these values here then you know, if I assume some row sum condition that will freeze that will condition on that will determine this element here, but that should not change the value of this component, whereas these knowing these guys will definitely constrain this. So my mental picture doesn't line up. Okay, yeah, so these two I'm kind of I can accept what happened? Let me look at the corresponding statement in the original paper. There's a transcription error.

[42:00](https://www.youtube.com/watch?v=n63wR7typW0&t=2520s) So for us R is a single singleton and now it's a slightly bigger set, but that's Okay, so this [unclear] here is a, j₀. We would understand this observable based on E is the parameter space which we're ignoring. $Y_{R\times I}$ that's this whole thing here. And okay. freezing all these guys. Oh. Okay. So I believe this translation Oh. Okay, no, I see now. Okay, crucially this is… Okay, no, it was my misreading.

[43:01](https://www.youtube.com/watch?v=n63wR7typW0&t=2581s) Yeah, the AI was being very cryptic. So I thought $x_{c,\cdot}$ meant $x_c$ with… where the second component is everything except j₀. So what's going on here? So $x_{c,\cdot}$ is the entire row. Yeah, so if you freeze this row and you if you measure this row and you measure all the columns other than j₀. So if you measure all this data and you ask, what does this tell me about this cell?

[43:38](https://www.youtube.com/watch?v=n63wR7typW0&t=2618s) Then all this extra information is actually not relevant. Just knowing these two elements already gives as much control on this cell as all this extra data. Okay. So another way of saying that is that if you have this grid, if you condition this to be fixed, then this measurement and these measurements are conditionally independent of each other.

<a name="t2653"></a>

## The Sudoku analogy

[44:13](https://www.youtube.com/watch?v=n63wR7typW0&t=2653s) Okay, so that's another type of conditional independence that is present in this picture. Yeah, and that actually is consistent with my mental picture of having row and column constraints. I can imagine kind of a Sudoku type of thing, you know? So, you know, if, like if you already know these two cells here, then, you know, you can already that already gives you all the Sudoku information you need, that constrains, some components of the cell here.

[44:47](https://www.youtube.com/watch?v=n63wR7typW0&t=2687s) And filling in the rest of the Sudoku isn't giving you any additional information apparently. Now you would think like it there's a sort of it looks like it might because you know, if you do the Sudoku, right? If you know these two cells, you know that this row sums to zero and that will give you this value here and then from here to here, you get a different route to fill in the cell.

[45:15](https://www.youtube.com/watch?v=n63wR7typW0&t=2715s) But I think what's going to happen is that, you know, these column sum and row sum constraints are actually compatible with each other, okay? Because the sum of the column sums and the sum of the row sums have to agree. And so even though it looks like there are two different ways to constrain the cell, they have to actually give you the same value. I think this is related to a certain group being abelian later on in the argument. But yeah, so this is probably an important technical conditional independence property.

[45:52](https://www.youtube.com/watch?v=n63wR7typW0&t=2752s) All of these properties are obtained by extending your system by this previous construction by sort of viewing this triple as the initial object of an array. This is something that's called the arrow construction in nilspace theory. Yeah, and it's also the basic building block in Host–Kra theory too. Normally with k = 2 rather than k = 3, but that's it's the same type of thing.

[46:28](https://www.youtube.com/watch?v=n63wR7typW0&t=2788s) Yeah, so you take an extension, you apply the saturation axiom and then you just see what you get. Okay. So yeah, two expectations have to agree and when you unpack it, you get these sort of various properties. Okay, so there's All right, so there's various non-trivial conditional independence properties that are consequences of saturation. All right. Next thing. Okay, I've managed to make it to page five. Okay, so actually almost halfway through this sub reading.

[47:08](https://www.youtube.com/watch?v=n63wR7typW0&t=2828s) Okay, so maybe this and one more reading will give us an initial skeleton of the proof. Okay. I mean, there's still things I don't understand yet. Firstly, where do these characters come from? I have a vague idea that these characters are going to come from unitary components of some projection operators, with some Markovian conditional expectation operators. And secondly, where does automorphism G come from? That's the one thing I still have not digested. I mean, I'm pretty sure that's like section five or something, but yeah, we'll see.

<a name="t2868"></a>

## The operator square and active spaces

[47:48](https://www.youtube.com/watch?v=n63wR7typW0&t=2868s) Okay, the operator square. ρ₂ is the law of this grid. Okay, and every cell has the law of μ, which is the law of Okay. So every cell Hilbert space is the same. Okay, yeah. So the observables coming from a single cell, yeah, these let's say the L² observables are just the Hilbert space L²(μ). Okay, so there's like nine copies of H embedded inside the observables here. Not independent or anything. Well, partially independent.

[48:26](https://www.youtube.com/watch?v=n63wR7typW0&t=2906s) Define the active space of a slot j. Okay, so we pick a slot j, let's say j = 2, just for the sake of argument. Now we're back to ρ₁. ρ₁ is the law of this triple. The active space So what we do is that we take all the observables coming from the other two coordinates and project that onto xⱼ. And that's some subspace of all observables.

[49:02](https://www.youtube.com/watch?v=n63wR7typW0&t=2942s) So, these are all the… Yeah, this basically represents all the things that you can measure based on knowledge of the other two coordinates. Okay? So, to get back to this row-sum example. Suppose each cell only had two observables, let's say X and Y. Okay? And so there's X₂ and Y₂, X₁ and Y₁ and X₃ and Y₃.

[49:36](https://www.youtube.com/watch?v=n63wR7typW0&t=2976s) Okay? So, your observables here will be functions of X₂ and Y₂. These are all the observables that you can measure in this cell. And suppose that you had a constraint that the X's sum to zero. Okay? So, these guys are constrained, but the Y's had no constraints. These were just independent random variables and these were constrained random variables. So, if you observe this cell and this cell, so if you measure X₁ and Y₁, X₃ and Y₃, that fixes X₂, but it doesn't tell you anything about Y₂.

[50:10](https://www.youtube.com/watch?v=n63wR7typW0&t=3010s) So, the type of functions that observables in the second cell that you can get by projecting from things in the [other] two cells, those are only the functions of observables coming from X₂. So, in this toy example, that's what this Aⱼ would look like. So that's what they call the active space. So I guess that's the portion… Those are the observables that actually somehow talk to the other cells. So here Y₂ is independent of Y₁ and Y₃, so it doesn't get to be part of the active space, but this is the active space.

[50:46](https://www.youtube.com/watch?v=n63wR7typW0&t=3046s) Okay. So this is a Hilbert space. I'm curious as to whether it's an algebra. I don't know if it comes from a factor. This space doesn't… It's not obviously closed under multiplication. It's only closed under addition and you take the closure, so it's actually a Hilbert space. Okay. And then there's a projection, let Pⱼ be the projection onto this active space. So in this toy example, that would be projecting out the Y variable and just restricting to a function of X.

[51:21](https://www.youtube.com/watch?v=n63wR7typW0&t=3081s) Okay. Right. So at the one-dimensional level, you have this active space. So every cell gets an active space. And then so therefore at the grid level, every cell gets two active spaces. There's a row active space coming from identifying this row with a copy of ρ₁, and there's also a column active space. So the row active space is all of the observables in this cell that you can infer from measuring these two cells, and then there's also a column [active] space.

[52:04](https://www.youtube.com/watch?v=n63wR7typW0&t=3124s) They should morally be the same, I think. But you know, but I guess at this stage you can't actually enforce that. But then they just intersect the two. Okay, so this is combined space, $D_{a,j}$, which is all the observables that can be obtained either by projecting something from the rest of the row or from something from the rest of the column.

[52:37](https://www.youtube.com/watch?v=n63wR7typW0&t=3157s) All right, so there's $P_a$, which is the projection onto this, the row space, and there's Pⱼ. And then this is joint projection. And it turns out these projections commute. That's a lemma which will come down here. Yeah, so I mean, in my mind they're actually equal, but well I guess what seems to be easy is that these commute so that you also combine them and you get a joint projection. Okay.

<a name="t3191"></a>

## Row and column Markov operators

[53:11](https://www.youtube.com/watch?v=n63wR7typW0&t=3191s) If you have various indices, okay, so r, s, t, I don't know, let's call them one, two, three arbitrarily. And given a point a state in the space X, we have a row Markov operator. So we fix an a. I think a is not going to be relevant here. r, s, t. We want to transition from s to t.

[53:40](https://www.youtube.com/watch?v=n63wR7typW0&t=3220s) So this is a Markov operator. So you pick you start with an observable h, which I think is living first in the… So you have an observable living in the t cell. And this Markov operator I think it's going to turn this observable into an observable in the s cell. And it's defined if you want to evaluate this at a state u in the s variable, you Okay, you fix the cell here. You fix the r cell to be v. Okay,…

[54:20](https://www.youtube.com/watch?v=n63wR7typW0&t=3260s) Yeah, so you're asking yeah, so if you can already measure something from the t variable and you decide to fix v here, what is the new observable you get in the s variable? And that's what they call $L_{a,s\leftarrow t}(v)h$. So an example I find instructive, suppose your process here is just three random variables which are independent other than the fact that they sum to zero.

[54:57](https://www.youtube.com/watch?v=n63wR7typW0&t=3297s) And suppose you already have a function of X₃ and you want to push it to be to become a function of X₂ conditioning on X₁ being some fixed v. You see, so if you fix X₁ to be v, then X₂ is now constrained to be like what? −X₃ − v, or X₃ is −X₂ − v. So when you condition this function X₃ to be a function of X₂, you using this conditioning, what you get is I think X Yeah, you get a certain reflection of h.

[55:33](https://www.youtube.com/watch?v=n63wR7typW0&t=3333s) So in this case, this Markov operator is kind of a reflection of F around v. In contrast, you know, so if you have no constraints, X₁, X₂, X₃ are unconstrained, then, you know, fixing v doesn't do anything and projecting h to be a function of X₂ will just project h to be the integral of just the average.

[56:02](https://www.youtube.com/watch?v=n63wR7typW0&t=3362s) So h gets replaced by its mean. And if you're in a hybrid situation like this, where the Y's are unconstrained and the X's are constrained, then I think what this operator does, like if you have a function of X₃ and Y₃ and you apply this Markov operator, in the X component, you would just do this change of variables, but in the Y component, you just you take an average.

[56:29](https://www.youtube.com/watch?v=n63wR7typW0&t=3389s) So it will project out the Y component and it will apply this Sudoku type completion transformation in the X variable. So that's kind of what these operators are like. All right, so it turns out to be a contraction. Okay, so you've got these row Markovian operators and then there's also a column Markovian operator. Yeah, okay. And then yeah, this is a really cool step. I saw it in the original paper, so let's actually take a look at that.

[57:07](https://www.youtube.com/watch?v=n63wR7typW0&t=3427s) Yeah, so that's the one time when the AI actually decided to draw a picture, and that was actually quite useful. You know, these tools are capable of good exposition, I think. It's just somehow the way that they are prompted and the way they reviewed, I think also the pace at which these AI companies push out these results as fast as possible, they're really sacrificing the readability of the papers because that's just not a priority for them.

[57:36](https://www.youtube.com/watch?v=n63wR7typW0&t=3456s) But honestly, I think they could be much better at explaining these things and I wish they would put more effort into good exposition and not just on just, you know, racing to be the first to prove something. I mean, that's such a toxic goal at this point. But yeah, so there's this rather useful picture in the original paper where they're showing this grid.

[58:09](https://www.youtube.com/watch?v=n63wR7typW0&t=3489s) So in general, it's a k × k grid and not a three by three grid, but they're they grouped the indices one to k into three non-empty sets but in the k = 3 case, they're just indices. Yeah. So basically, what's going to happen is that if you freeze one of the if you take a row, say, and you freeze one of the coordinates, then you've got this Markovian operator that projects any observable here to an observable here.

[58:40](https://www.youtube.com/watch?v=n63wR7typW0&t=3520s) And so what they're doing in this three by three grid is that they're actually going to freeze five of the nine cells. And then this creates four projection operators and their adjoints. So it turns out that you want to go backwards, that's just the adjoint operator. And the key fact is that all these projections commute with each other, that this forms a that there's a commuting square.

[59:09](https://www.youtube.com/watch?v=n63wR7typW0&t=3549s) Actually, they don't all commute, but enough of them commute that you get this property. So this is a key compatibility condition between the horizontal and vertical projections. See, it's analogous to what I said before like in the toy model that the fact that the row sums to zero and the column sums to zero are compatible in a certain sense. And that you know, so in the Sudoku world, right?

[59:36](https://www.youtube.com/watch?v=n63wR7typW0&t=3576s) If you freeze these three these cells, then this cell, you know, you can solve once you know the value here, the row Sudoku lets you solve for this guy and the column Sudoku lets you solve for this guy or you could do the other way around. But the key fact in this setup is that they are compatible. So there's some commutativity. So that's in the original paper, but we're working in the simplified version, so we'll get back here.

<a name="t3607"></a>

## What remains to be read

[1:00:07](https://www.youtube.com/watch?v=n63wR7typW0&t=3607s) Okay, so I'm about to wind up for today, but just to sort of see where we're at. Okay, so the next step is to establish these rectangle identities. Okay. And this implies some nice commutativity properties. Like the fact that the row projections and column projections commute. And then at some point these projections they're going to be decomposed in polar form into magnitudes and unitary components. And the unitary components will also obey some nice law.

[1:00:44](https://www.youtube.com/watch?v=n63wR7typW0&t=3644s) Yeah, some law like this. And things are going to be nice and abelian. And so some nice abelian unitary groups start showing up. And then we're going to take some Pontryagin [duality]… We'll apply some characters to that and that will extract out Sorry, it's going to extract out these characters which will obey certain exactness properties. So there's going to be some identity which is going to be the analog of these row and column sum constraints that I've been talking about.

[1:01:18](https://www.youtube.com/watch?v=n63wR7typW0&t=3678s) The analogue is going to be these sort of products of characters lining up. Okay, that's what this paper calls exact lines. And then that's about as far as… Okay, so then we're entering the part that I have not read. But somehow from that we can start creating a function whose shifts correlate with a certain automorphism applied to these characters. I still don't know what this G is, but that's kind of the final proposition that we wanted. Okay, so we are nearing the end of the reading. So I will stop here.

---

[← Part III](part-03.md) · [Series index](README.md) · [Original captions](raw/part-04.txt)

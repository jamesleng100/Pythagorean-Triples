# Part III — The tail algebra, array limits and saturation

Terence Tao’s *Reading the solution to Rokhlin’s problem on strong mixing*  
[Watch on YouTube](https://www.youtube.com/watch?v=R1G8csiOboc) · 48:26 · 25 December 2026

[← Part II](part-02.md) · [Series index](README.md) · [Original captions](raw/part-03.txt) · [Part IV →](part-04.md)

> Edited from YouTube’s English auto-captions. The topic headings are editorial. Brackets mark supplied or uncertain wording. Use the timestamps to check the audio and on-screen mathematics.

> **A note on array height.** Tao later clarified in the [Part III description](https://www.youtube.com/watch?v=R1G8csiOboc) that the full proof constructs arrays of arbitrary height to obtain saturation. Only then can it truncate to height two. The simplified argument assumes saturation at the outset.

## In this reading

- [00:02 · The remaining problem in Proposition 5.5](#t2)
- [03:54 · Reducing to a stationary process](#t234)
- [06:58 · Projection onto the tail algebra](#t418)
- [13:53 · Passing to limits and building the initial array](#t833)
- [23:01 · Graph regularity as a model for extensions](#t1381)
- [26:20 · Parameters and saturation](#t1580)
- [31:12 · Conditioning on a three-by-three grid](#t1872)
- [35:19 · Rectangle identities and polar decomposition](#t2119)
- [40:37 · Questions about the proof and its notation](#t2437)
- [45:10 · Simplifying the argument for three-fold mixing](#t2710)

<a name="t2"></a>

## The remaining problem in Proposition 5.5

[00:02](https://www.youtube.com/watch?v=R1G8csiOboc&t=2s) Hello again. So I had a couple of issues with my previous recording. So I had been planning to continue reading the Rokhlin paper. I'd done two readings already and then I recorded a third reading and it turned out that I was using a cloud recording while my internet was very spotty and as a consequence the recording was unusable. Which was a shame because it was the first time I had read a certain portion of the paper and it's like I can only do that once.

[00:31](https://www.youtube.com/watch?v=R1G8csiOboc&t=31s) I did try again to reread that section and I did another recording though this time with the benefit of hindsight knowing what I was reading. But there was still the same problem with the audio. So at that point I had decided to give up on recording my live reading of the paper and I started reading it myself by sort of traditional pen and paper and then turning to AI.

[01:01](https://www.youtube.com/watch?v=R1G8csiOboc&t=61s) But then I realized actually that so I thought to stop the series because once there's a gap in the reading the subsequent readings might not make much sense. But actually I have now kind of got to the point where it's possible to kind of get back on board again. So what I'm going to do here is sort of summarize what I've been doing for the past day or two going through this paper.

[01:29](https://www.youtube.com/watch?v=R1G8csiOboc&t=89s) And then I'll show you where I'm at and then that's where we'll continue with the next session. Okay, so at the end of the previous session we had understood one half of the argument of the proof of the Rokhlin theorem. And the main challenge was then to get to this Proposition 5.5. So if I can go and find Proposition 5.5.

[01:55](https://www.youtube.com/watch?v=R1G8csiOboc&t=115s) So 5.5 is this statement that implicitly, if you have a counterexample to Rokhlin's conjecture, then you can define something called a saturated array object which at the time I didn't understand what it is. Now I understand what it is. Plus some additional data. So there was some character type objects indexed by an abelian group. At the time I didn't know where this abelian group comes from.

[02:21](https://www.youtube.com/watch?v=R1G8csiOboc&t=141s) I now have a fairly good idea where it comes from. Plus an automorphism. This automorphism is still mysterious to me. And then some functions coming from the failure of strong mixing such that certain correlations between this function shifted and certain characters where the frequency is also being moved around by this automorphism, these correlations are large.

[02:49](https://www.youtube.com/watch?v=R1G8csiOboc&t=169s) And this will give a contradiction because we've already gone through a complementary Proposition 6.1 which basically says that under the same kind of setup, this correlation goes to zero where you have both mixing and zero entropy. Zero entropy is important. And zero entropy is produced by this proposition. Okay. But this proposition is on page 32. There's about 29 pages needed to prove this proposition and that was quite a lot.

[03:17](https://www.youtube.com/watch?v=R1G8csiOboc&t=197s) Especially for an AI text where it is actually quite dense and not fun to read to be honest at various places. But the initial reductions were fairly straightforward. So I had in the recording that I'm not uploading because it is just you know the audio is just unusable. I had gone through the first two sections of this setup. So where does it start?

<a name="t234"></a>

## Reducing to a stationary process

[03:54](https://www.youtube.com/watch?v=R1G8csiOboc&t=234s) All right. So there's a first reduction which turns out to be standard. It is due to yeah, okay, it's attributed to. That you can if you have a counterexample to the Rokhlin conjecture, Rokhlin problem, then you can assume without loss of generality that you have zero entropy. All right. So on the right, you can see in two different colors, I've actually gone through this twice in two separate aborted recordings.

[04:29](https://www.youtube.com/watch?v=R1G8csiOboc&t=269s) And this time around, I will go fairly quickly through it. It does have one nice trick in it, which I will try to highlight. Okay, now let's pick a different pen. Let's pick blue. Okay, let's say k = 3 for instance. And we assume that we have a counterexample to the Rokhlin conjecture. So we have a two-mixing system which is called X. And we have three observables, g₁, g₂, g₃.

[05:15](https://www.youtube.com/watch?v=R1G8csiOboc&t=315s) And they don't mix. So there are some shifts which for some idiosyncratic reason, the AI calls d₁(b), d₂(b) and d₃(b). And we will assume that these averages do not converge to the product of the averages. Okay, so there is a failure of joint independence here. And these are three shifts which are increasingly separated so they are and crucially actually, we will use the fact that we are working on the integers to order the shifts.

[05:58](https://www.youtube.com/watch?v=R1G8csiOboc&t=358s) So that d₃ is the biggest, d₁ is the smallest. So this is another place where we're actually using the one-dimensionality of the system to allow for… and we'll see why the ordering is important shortly. Okay, now so this system may have positive entropy. So this system could have a lot of randomness in it. But so it turns out Okay.

[06:25](https://www.youtube.com/watch?v=R1G8csiOboc&t=385s) Yeah, so you can think of X as a stationary process. Okay, so you know, you can think of this g₁, g₂, g₃ as three separate coins and we're flipping three coins at every time. And pairwise they are sorry, and then if you take these three very widely separated times, the first coin at the first time, the second coin at the second time, and the third coin at the third time, they're pairwise independent, but they're not jointly independent.

<a name="t418"></a>

## Projection onto the tail algebra

[06:58](https://www.youtube.com/watch?v=R1G8csiOboc&t=418s) Okay. Now, given any stationary process over the integers, there is an object called the tail algebra. Okay, so what this is that for any time −M, you take all the events up to time or all the observables up to time −M. So you look at all the coins up to this time period and that gives you some σ-algebra. So that represents all the events that you can measure in the past up to −M. And then you send −M to −∞ and you shrink it and there's some residual σ-algebra, which is called the tail algebra.

[07:34](https://www.youtube.com/watch?v=R1G8csiOboc&t=454s) And that's all the measurements that you can make if you only have access to the very distant past. Okay? So that's a very small algebra compared to the whole σ-algebra. There's very few events in general that you can discern just from knowing the extreme distant past of your process. It's only if your process is very deterministic that you expect a lot of information to be available here. Famously, we have the Kolmogorov zero–one law.

[08:11](https://www.youtube.com/watch?v=R1G8csiOboc&t=491s) This is maybe the first place where you learn about tail algebras in probability theory. If you have IID coins, if you have an IID process where every single coin is independent, the Kolmogorov zero–one law is a statement that the tail algebra is trivial. So that so any event which is only sensitive to the distant past, so anything that involves a limit going off to negative infinity, it must either be almost surely zero or almost surely one. Those are the only options.

[08:40](https://www.youtube.com/watch?v=R1G8csiOboc&t=520s) Okay? So for a Bernoulli system, the tail algebra is trivial. But for other systems, the tail algebra may not be trivial. To give a simple example, imagine you flip one coin once and it's this and then the coin never changes. So suppose you have a coin which is either always tails or always heads. Then the value of that coin is in the tail algebra because, you know, no matter how far in the past you go, you can observe the value of that coin. So in that case, the entire algebra is contained in the tail algebra.

[09:09](https://www.youtube.com/watch?v=R1G8csiOboc&t=549s) But yeah, but often the tail algebra is very small. And then so this is fact. So one reason or one way to quantify the fact that the tail algebra is small is that the tail algebra always has zero entropy. Okay, there is the average entropy produced per time unit in the tail is zero. Yeah, so and you can see so in these two examples, you know, in the case of Bernoulli systems, there's a lot of entropy in the whole system, but the tail is trivial, so it has zero entropy.

[09:45](https://www.youtube.com/watch?v=R1G8csiOboc&t=585s) And in this other deterministic system, the tail consists of just one coin, and that is also zero entropy. Okay, so this is not hard to prove. It comes from entropy inequalities, but I'm going to skip it. But the main observation which I thought was kind of cute. Okay, so if three-mixing fails… [It works] for any k, but I'll just do it for three. If three-mixing fails for the full system, then it also fails for the tail algebra.

[10:32](https://www.youtube.com/watch?v=R1G8csiOboc&t=632s) Okay? So, you can localize or you can project the counterexample onto the tail algebra. And so from these two facts, you get as a corollary, without loss of generality, you can assume zero entropy. Okay? So, you can always restrict to the tail algebra and the tail algebra automatically has zero entropy. So, you get zero entropy for free. So this is an old observation. Oh, and in fact, the proof is still here, so I can actually just borrow the proof.

[11:02](https://www.youtube.com/watch?v=R1G8csiOboc&t=662s) Yeah, so the proof is kind of cute. So you start with a counterexample in the original system. So, g₁, g₂, g₃ are measurable in the original system. And then you just project the last guy, the guy which is most into the future, to the tail algebra, which in the AI paper for some reason is called 𝒞. I've no idea why. Okay, so this is the tail.

[11:29](https://www.youtube.com/watch?v=R1G8csiOboc&t=689s) So, the first claim is that you can project at least the final function to the tail algebra for free. And the reason is that if you take the difference between this correlation and this correlation, these two factors stay the same, so you can pull out a factor of g₃ − g̃₃. And then you can use shift invariance and you can get rid of the shift by d₃ and you can subtract d₃ from the other two shifts. And then by doing so, these two guys move into the past.

[11:58](https://www.youtube.com/watch?v=R1G8csiOboc&t=718s) Okay? Remember d₁ and d₂ and d₃ are ordered. And they are increasingly separated as there's a subsequence of the sequence of these that are going off to infinity and the gaps are going to infinity. So, these shifted times are going off to the distant past. And so asymptotically, these factors will become measurable in the tail algebra. So is the product. On the other hand, the difference between a function and its conditional expectation will be orthogonal to the σ-algebra.

[12:29](https://www.youtube.com/watch?v=R1G8csiOboc&t=749s) And so that's why this guy goes to zero. So you can for free replace the final factor here by the tail. Okay, but that used the fact that you were at the end. What about say g₂? Okay, so now that you've replaced g₃ with the tail projection, now you do the same thing for g₂. So you replace g₂ with this projection and you do the same the difference between those two, you can then pull out this difference g₂ − g̃₂.

[12:58](https://www.youtube.com/watch?v=R1G8csiOboc&t=778s) You get you have a factor here which is still moving off into the distant past. So asymptotically, it's going to be in the tail algebra. This guy is orthogonal to the tail algebra as before. Now, this guy is being pushed into the future, but the function that is pushing is already in the tail algebra. And the tail algebra is shift invariant. So even though there's a future shift here, this is still in the tail algebra. So again, you have two factors which are essentially in the tail and one guy which is orthogonal to the tail.

[13:25](https://www.youtube.com/watch?v=R1G8csiOboc&t=805s) So again, this error goes to zero and you can for free replace this function by this function. So you can also make this guy in the tail algebra. And then you can do the same thing for g₁. And that's basically how you achieve this reduction. So I thought that was a nice use of ordering. Okay, so that was yeah, so that's all of section two is this reduction to the zero entropy case. Okay, so that's a couple pages out of the way.

<a name="t833"></a>

## Passing to limits and building the initial array

[13:53](https://www.youtube.com/watch?v=R1G8csiOboc&t=833s) The next reduction is an application of… It's a type of what I call the Furstenberg correspondence principle. Right, so we've got all these shifts, these very large shifts d₁, d₂, d₃ and it's not just one shift, it's a sequence of shifts. And we've got these mixing properties that say that if you like you've got two-mixing, so we've got these three shifts which are being separated from each other. And so, you know, given any observable, you can shift it by d₁, you can shift it by d₂ or shift it by d₃.

[14:51](https://www.youtube.com/watch?v=R1G8csiOboc&t=891s) And you can have three observables shifted in three different ways. And asymptotically, we know that any two of them are sort of asymptotically independent. That's two-mixing, but the triple may not be asymptotically independent. Yeah, that's the whole setup that we have. Now it's sort of annoying that we have this asymptotic business. It'll be nice to have perfect independence rather than asymptotic independence.

[15:27](https://www.youtube.com/watch?v=R1G8csiOboc&t=927s) So you would like to somehow take pass to a limit as yeah, so these shifts are being indexed in this paper by this by b for some reason. Okay. And so you'd like to somehow pass to a limit as b goes to infinity and takes sort of infinitely separated shifts and end up with a system where you have perfect independence at the pairwise level, but still no independence at the triple level.

[15:55](https://www.youtube.com/watch?v=R1G8csiOboc&t=955s) So, it turns out that we do have a mechanism for taking this kind of limit. And so the philosophy of the Furstenberg correspondence principle is that it's okay to sort of take infinite limits where certain shifts or averages go off or scales go off to infinity. And there's various ways to do this. Some people like to use weak compactness type arguments using things like Prohorov's theorem or the Banach-Alaoglu theorem, you pass to subsequences so things all these measures converge in some vague or weak-star sense.

[16:28](https://www.youtube.com/watch?v=R1G8csiOboc&t=988s) But you can also use ultrafilters which is my preferred way of doing it. They're all about the same. There's various devices to jump to a limit. So what you can do… Okay, so sort of schematically what happens is that you know, you've got your infinite process X, okay? So it's an infinite sequence of numbers. You can shift this you can sample this process at three different locations, d₁(b), d₂(b), d₃(b).

[17:10](https://www.youtube.com/watch?v=R1G8csiOboc&t=1030s) So you can sort of look at all your coins in some neighborhood here and some local coins near d₂ and look at coins near d₃ and you just rearrange those. You take these three samples or windows of your process and you stack them on top of each other. So you move d₁, d₂, d₃ to the origin and you stack them and then you sort of extend these windows off to infinity and you let b go off to infinity and you can pass to a suitable limit, okay?

[17:39](https://www.youtube.com/watch?v=R1G8csiOboc&t=1059s) And that there is there's a way to do it using ultrafilters and you can also use some sort of compactness type thing. And you basically end up with three different processes. You can end up instead of having a single process. So if you schematically if a process if a stationary process is represented by a dot, you can create this sort of triple of three dots corresponding to three different windows.

[18:04](https://www.youtube.com/watch?v=R1G8csiOboc&t=1084s) And so you get three different copies of the same process. Each of these processes has the same law as your original process and any pair become in the limit completely independent. That is what strong mixing gives you, but the triple is not jointly independent. So you can pass to a limit and you can get this triple of processes which have got exact pairwise independence but not triple independence.

[18:31](https://www.youtube.com/watch?v=R1G8csiOboc&t=1111s) But then it turns out you can iterate this and it's crucial for the argument actually that you don't stop at just one level of this process. You can then take so instead of take you can take three windows like this and then you shift those windows again by a much larger so you take another pair of shifts but much further along the subsequence so it's much further much wider sort of time gaps.

[19:07](https://www.youtube.com/watch?v=R1G8csiOboc&t=1147s) And you create something which to an additive combinatorist looks a lot like what we call a generalized arithmetic progression. It's like a progression of progressions. And so you can get these nine windows and you arrange them in this way. So when you do so you end up with this now a system of nine processes which have got a variety of properties. Any row or column of this process will have the same law as the triple here.

[19:43](https://www.youtube.com/watch?v=R1G8csiOboc&t=1183s) But furthermore, I think yeah, the way it's normalized, I think any two columns will be pairwise independent but the triple columns may not be jointly independent. Yeah, so again because of strong mixing, you know, so if you fix b₁ and you make b₂ large enough, the entire triple here becomes asymptotically independent of the entire triple here. So in the limit, you get perfect independence of this column and so forth. Unfortunately, you don't have the same thing for the rows.

[20:18](https://www.youtube.com/watch?v=R1G8csiOboc&t=1218s) There is now an asymmetry because b₂ is much larger than b₁. This process here is it's not symmetric necessarily. Those of you who are familiar with either Host–Kra theory in ergodic theory, or nilspaces, or the Gowers uniformity norms will sort of recognize, you know, this is kind of like a parallelogram. This is an edge and you know, and you can imagine you can keep going and you can create parallelepipeds and things like this, except that instead of being two points per side, we have three points.

[20:52](https://www.youtube.com/watch?v=R1G8csiOboc&t=1252s) But otherwise, it's a very similar type of structure. These things will resemble what I call cubical measures, Host–Kra measures. In ergodic theory, the Host–Kra theory is more geared towards weak mixing than strong mixing. In Host–Kra you rely very much on averaging over all scales using the ergodic theorem. Here we're taking a subsequence of scales only. And we are not using the ergodic theorem. That's not available.

[21:20](https://www.youtube.com/watch?v=R1G8csiOboc&t=1280s) Well, it's not useful. But the price you pay is that we lose some of those symmetries that you have in the Host–Kra setting. But it turns out that you don't need the symmetries. So that creates yeah, so this construction gives rise to what the paper calls an initial array. So they actually iterate this construction for any dimension. Although I have since asked an AI, we can stop here.

[21:48](https://www.youtube.com/watch?v=R1G8csiOboc&t=1308s) I only need the one-, three- and nine-point grids here. I do not need any higher-dimensional grids, but there's nothing stopping you from actually doing this for any dimension. And yeah, you can create a grid on $X^I$, $X^{I\times I}$. Here I is one, two, three. Okay. And there's a process on each one, a shift invariant measure.

[22:20](https://www.youtube.com/watch?v=R1G8csiOboc&t=1340s) And it obeys various axioms and I kind of mentioned… So that's a standard correspondence argument. We sort of we abstract away these very large shifts and then [pass] to this sort of tower of arrays of processes now. But now we have some nice mixing properties. But you can do better. So these particular yeah, so you get some independence properties this way, but you'd like to get some more. And it turns out that there's a class…

<a name="t1381"></a>

## Graph regularity as a model for extensions

[23:01](https://www.youtube.com/watch?v=R1G8csiOboc&t=1381s) …of… Yeah, so the next step is the way I think of it is the regularity lemma type approach. So there is a strong analogy between ergodic theory and graph theory, as it turns out. Not super obvious.

[23:15](https://www.youtube.com/watch?v=R1G8csiOboc&t=1395s) It's clearer if you use what's called the graphon approach to the theory of large graphs. One way to think about a graph, if you take a bipartite graph for instance, you can think of a bipartite graph in probabilistic terms as you know, you can pick a random vertex on this side, a random vertex on this side, and you ask, are these two vertices connected by an edge? Yes or no, that's an event.

[23:57](https://www.youtube.com/watch?v=R1G8csiOboc&t=1437s) And it can be yeah, so it's true or false. Now, some [bipartite] graphs are pseudorandom. And one way to think about what pseudorandom means is that if you partition the vertex set over here any way, so you take any kind of measurement of the left vertex to split it into various into some finite number or some bounded number of cells and you do the same thing on the right.

[24:27](https://www.youtube.com/watch?v=R1G8csiOboc&t=1467s) This subdivision, so making a small number of observables on the left vertex and the right vertex, if your graph is pseudorandom, then that doesn't give you any new information. It doesn't tell you it doesn't increase your ability to predict whether V and W will be connected. So if you have a pseudorandom graph of density P, no matter how many times you subdivide, as long as you subdivide a small number of times compared to the size of the graph, you will still be it will still look like a random graph of density P.

[24:58](https://www.youtube.com/watch?v=R1G8csiOboc&t=1498s) And so if someone asked you is are these two points joined by an edge, there's basically nothing you can do [but] just say, oh, with probability P it's connected and otherwise it's not. So that manifests as kind of conditional independence. The event that yeah, so the event that these two points are connected by an edge is independent of either the any observable of V or any observable of W or even both. So there's certain additional regularity properties that you'd like to have.

[25:39](https://www.youtube.com/watch?v=R1G8csiOboc&t=1539s) Now, the regularity lemma tells you that not every graph is regular. But if you're not regular, then basically there exists a partition of both sides that makes the graph basically regular up to some epsilon error, which I'm not going to talk about here. So graphs which don't have this conditional independence property can become conditionally independent if you add some more data to your graph, in this case vertex partitions. Now, in the case of ergodic theory, the analog of adding more partitions and things is to extend your original measure space to a bigger measure space or extend your system to a bigger system.

<a name="t1580"></a>

## Parameters and saturation

[26:20](https://www.youtube.com/watch?v=R1G8csiOboc&t=1580s) So the paper here introduces this notion of an array object, which is an extension of your initial array object. So you have your initial system X, but what you do is that you suppose that you basically these are partitions, but you create some additional parameters U and then you create a basically a product system, a Y which has X and U as factors and actually as independent factors.

[26:53](https://www.youtube.com/watch?v=R1G8csiOboc&t=1613s) So you take your original system, you flip some coins and you sort of randomly carve up your space in a certain way. And that gives you a bigger system Y. So that's an enriched process. And then you make the you do this array game but on Y. So you have the process Y, but you also have a triple of processes which are coupled in a certain way. And then you have a 3 × 3 grid and so forth.

[27:16](https://www.youtube.com/watch?v=R1G8csiOboc&t=1636s) And so you can generalize the concept of the initial array which comes from X with these sort of extended arrays which where you also have these extra partition data. And they obey certain axioms about independence and things which I will skip here. They also form a category. So given any such array object, you can extend it further to an even bigger extension by doing even more partitioning. So there's a certain way to define an extension.

[27:52](https://www.youtube.com/watch?v=R1G8csiOboc&t=1672s) And the whole point of doing this is that there is a regularity property so which I won't talk about here. It was introduced by my student Tim Austin. So there's a property called saturation or satedness that is analogous to hypergraph regularity actually. That yeah, it's a more sophisticated type of it's a certain conditional independence property of certain σ-algebras that yeah, so certain σ-algebras become independent in some sense.

[28:28](https://www.youtube.com/watch?v=R1G8csiOboc&t=1708s) And there is this proposition which is the analog of the regularity lemma that if you have a system which isn't saturated, there is an extension which is. And this is roughly speaking a Szemerédi-type argument. You know, you take a system, if it doesn't have a saturation property, then it turns out that there's a way to add you can partition it a bit more. You add some more parameters and it will get a little bit closer to being saturated and a certain energy will increase.

[29:01](https://www.youtube.com/watch?v=R1G8csiOboc&t=1741s) There's a bunch of numbers so L² norms of various conditional expectations that will increase every time you do this. And then you run what in combinatorics is called the energy increment argument. That's the modern name. I think initially it was called the index increment argument, but energy has become the modern name for this type of L² type quantity. And you just keep doing this until you saturate the energy and then that will give you your saturation.

[29:39](https://www.youtube.com/watch?v=R1G8csiOboc&t=1779s) So that's basically yes. Yeah, so the upshot is so sort of without loss of generality, you can assume [one is] in a saturated array. Okay, but you may after adding parameters. Okay, so these are two standard reductions. Okay, so one is passing to the tail and to give you zero entropy and then the other is to regularize to give you saturation. So you now have these two useful properties.

[30:18](https://www.youtube.com/watch?v=R1G8csiOboc&t=1818s) So yeah, saturation gives you all kinds of it allows you to count things. So in graph theory, there's a standard way to attack problems involving large graphs is that you first regularize the graph, you know, you add partitions so that things become regular and now you can start using that partition to count. Like you want to count how many triangles you have or quadrilaterals or some other pattern.

[30:40](https://www.youtube.com/watch?v=R1G8csiOboc&t=1840s) There are you get all these regularity properties which in the probabilistic language become all these conditional independence type properties and it's just very useful for counting things. But then you actually have to do all the counting. All right. So then there are still like 15 pages of calculation. You know, now that you have all this machinery, you…

<a name="t1872"></a>

## Conditioning on a three-by-three grid

[31:12](https://www.youtube.com/watch?v=R1G8csiOboc&t=1872s) Yeah, so there's there was still quite a bit of calculation going on here. Yeah, so there's a lot of focus on understanding the square. So this square of nine processes that have various independence properties. So this is you do lots of clever conditioning. So there's a picture down here which yeah, so this is the [3 × 3] square that shows up. And so you do things like you condition on these five processes you decide to be fixed.

[31:52](https://www.youtube.com/watch?v=R1G8csiOboc&t=1912s) And then if you have an observable which is coming from this process, you take the conditional expectation onto the σ-algebra from this process and that gives you some operator which is called $L_A(x)$. It turns out that even though there are five parameters here, because of all the conditional independence, it depends only on the X variable. And you can make a bunch of these operators.

[32:19](https://www.youtube.com/watch?v=R1G8csiOboc&t=1939s) I now having read more of this paper, I can see what's happening here. So in the Ledrappier examples, you may remember the Ledrappier examples had various linear constraints. Yeah, so the counterexamples to Rokhlin's conjecture in ℤ² or in finite fields contain all these linear constraints involving observables at different locations in time. And in the language of arrays, it turns out that there are constraints.

[32:57](https://www.youtube.com/watch?v=R1G8csiOboc&t=1977s) Yeah, so every row or column should have a certain constraint where there's some observable here, X₁, some observable here, X₂, some observable here, X₃. And there are various constraints of linear type that some measurement here, some measurement here, some measurement here adds up to a constant. And so all the examples that we had of bad systems that were not three-mixing had these sort of linear constraints. And I now understand what this paper is actually telling us is in fact every counterexample to Rokhlin's conjecture will have basically things of this type.

[33:37](https://www.youtube.com/watch?v=R1G8csiOboc&t=2017s) This the paper calls an exact something, an exact Yeah, in a previous reading I saw the word exact and I did not understand what it meant. But now I've read it. Yeah, okay, exact Okay, it's this is called a triple of exact functions. This is the AI's own terminology. I don't know what it comes I don't know where it comes from. But they are able to build all these exact functions. And these exact functions, I think they're going to become the characters.

[34:16](https://www.youtube.com/watch?v=R1G8csiOboc&t=2056s) They're what's going to be used to build the characters in Proposition 5.5, but I haven't understood whether how that's going to happen yet. But… Okay. But yeah, it's certainly this sort of additivity here, it reminds me of the additivity of Fourier characters. Yeah, so we have to somehow build these exact functions. Like we have to build this algebraic structure out of this system of processes.

[34:53](https://www.youtube.com/watch?v=R1G8csiOboc&t=2093s) And that's actually a somewhat familiar type of thing. I mean, the whole structure theory of [ergodic] measure-preserving systems, we do this all the time. You know, like maybe we'll consider eigenfunctions of your system and that tends to obey identities like this or there's some cocycles and cocycles obey cocycle equations which look a bit like this.

<a name="t2119"></a>

## Rectangle identities and polar decomposition

[35:19](https://www.youtube.com/watch?v=R1G8csiOboc&t=2119s) Anyway, the way they're managing the way that this paper is working is that it is taking these projections and it turns out that from all the conditional independence properties that you have once you have saturation, you have [unclear]… the diagram commutes. Yeah, you get lots of identities which they call the rectangle identities. These projection operators are compatible in various ways. There is a catch. [For] this to be true, you have to fix… There's always parameters floating about, but you have to fix those parameters first before you get these identities.

[35:59](https://www.youtube.com/watch?v=R1G8csiOboc&t=2159s) I think maybe not in this step, but the parameters show up later. Yeah, so Yeah, but if you ignore the issue of the parameters, yeah, so you get all these operators. They're not unitary or anything, they're just operators. They're bounded operators. They obey various identities, but through some algebra, you can do a polar decomposition of each of these operators. And so any bounded operator can be split up into its magnitude which is the square root of $TT^*$ times a phase, a unitary map.

[36:44](https://www.youtube.com/watch?v=R1G8csiOboc&t=2204s) And so they factor yeah, so they factor each of these projection type operators in polar form. And then by a little bit of algebra, they show that the unitary parts also obey a very nice equation. And it's basically yeah, so this is the equation that shows up. Yeah, it's basically a matrix, an operator version of this x₁ + x₂ + x₃ equals constant.

[37:18](https://www.youtube.com/watch?v=R1G8csiOboc&t=2238s) So a function of one variable, a function of another variable, a function of a third variable. And maybe think of it more of f of like f₁(x₁) + f₂(x₂). So some observable of the first process, some observable of the second process, and some observable of the third process adds up to a constant. And this is kind of a multiplicative version of that claim. So you have these unitary operators that obey some sort of multiplicative constraint. It turns out you can also make everybody commute, which is very nice.

[37:51](https://www.youtube.com/watch?v=R1G8csiOboc&t=2271s) So and all these observables are unitary, but in fact their range is actually a closed abelian subgroup of the unitary group. So this is nice abelian group that emerges. And these are characters, yeah, so they're multiplicative in the space. And then if you take a Fourier transform, you test this against various characters of this group, you then get lots and lots of exact functions.

[38:23](https://www.youtube.com/watch?v=R1G8csiOboc&t=2303s) So you can create these exact functions. And yeah, you yeah, so there's a lot of them. They complete a certain space. And then there's the steps that I have not yet understood where these exact functions are slowly converted into these characters that are going to be needed in Proposition 5.5. So this part I have not yet understood.

[38:57](https://www.youtube.com/watch?v=R1G8csiOboc&t=2337s) And Okay, so there's still about 10 pages to go which I have not yet processed before we can get to the final Proposition 5.5. Now, including this there's some technical issues with the parameters which you know, every time you shift your process, the parameters also shift. So it's like working over a non-trivial base. And so yeah, there's a lot of parameter adjustment in this in the rest of these notes.

[39:39](https://www.youtube.com/watch?v=R1G8csiOboc&t=2379s) So at this point I started struggling with reading just by pen and paper because it was getting… Yeah, the text here… The AI is using its own sort of cryptic notation which took a long time for me to parse. There's also some very basic issues I had. Just to give you one example, you know, so they had notation like this, they had observable h(z) and they're talking about L²(σ(h(z))).

[40:17](https://www.youtube.com/watch?v=R1G8csiOboc&t=2417s) And h(z) was a unitary map. So I thought that sigma referred to the spectrum and that the spectral theory, the spectral theorem was somehow secretly being used here. That turns out not to be the case. σ here means the σ-algebra of h(z). And this was not clear to me. In fact, the only way I could work this out was by consulting an AI.

<a name="t2437"></a>

## Questions about the proof and its notation

[40:37](https://www.youtube.com/watch?v=R1G8csiOboc&t=2437s) So maybe I'll now switch to my AI. So in addition to reading the paper, I've started to consult an AI about some of it. I just show you a little bit of what I've been talking to the AI about. Okay. So there's a summary here which I still haven't… Actually I should read this at some point again.

[41:09](https://www.youtube.com/watch?v=R1G8csiOboc&t=2469s) This was a high level summary. But asked a couple questions. Yeah, so this initial reduction to the tail zero entropy, it reminded me of a very nice paper of my student Tim Austin where he resolves something called the weak Pinsker conjecture that roughly speaking, you can split any measurable dynamical system into a Bernoulli type system and a system of small entropy. And I thought that was related that was what was going on here.

[41:41](https://www.youtube.com/watch?v=R1G8csiOboc&t=2501s) Turns out it's related but not exactly the same thing. I mean, Austin does answer a question of Furstenberg and from the same paper that has this tail reduction, but it's a different section and they're not quite related. But anyway, so that actually saved me a bunch of work because I was thinking about reading Austin's paper, but Austin's paper is 139 pages. And so I will I don't need to read that for this particular project.

[42:22](https://www.youtube.com/watch?v=R1G8csiOboc&t=2542s) Another thing I noticed while reading the paper was that while the paper generates arrays of any dimension, so you know, so there's the zero-dimensional array, there's the one-dimensional array, there's the two-dimensional array. But it keeps going. It does three and four and five. But it never seemed to use the higher ones. But it turns out that so I asked whether this was the case and the AI confirmed that you don't actually need any arrays beyond the second.

[43:03](https://www.youtube.com/watch?v=R1G8csiOboc&t=2583s) The AI just yeah, it did more regularization than was actually needed. So that was conceptually nice. Okay, so it sort of conceptually simplified the argument for me. The use of this commuting square to build an abelian group, it reminded me of a similar looking similar tool in model theory. There are also connections between model theory and [ergodic] theory, which I won't be able to talk about here.

[43:38](https://www.youtube.com/watch?v=R1G8csiOboc&t=2618s) But yeah, this is a sort of famous picture in model theory, which I won't be able to reproduce exactly, but it looks something like this. So instead of having a three by three grid, I think if you have six points or something, six theories or models or something which have various constraints between them. If the constraints are of a certain type and you assume not saturation, but what's the model theoretic term? Like non-forking or something.

[44:12](https://www.youtube.com/watch?v=R1G8csiOboc&t=2652s) Then you can show that the that your theory is generated by a group. And I asked if there was a connection. And they said that it was analogous, but you couldn't use one to derive the other. Okay, but there was definitely some parallels. Okay, but it wasn't close enough that I needed to review the group configuration lemma before reading this paper.

[44:45](https://www.youtube.com/watch?v=R1G8csiOboc&t=2685s) But that was okay, so that was another question I asked. Yeah, and then as I said, I was confused what the sigma meant, but then AI explained it to me and then it made sense. So that was helpful. Yeah, so using one AI to resolve very cryptic comments of the other AI that is helpful.

<a name="t2710"></a>

## Simplifying the argument for three-fold mixing

[45:10](https://www.youtube.com/watch?v=R1G8csiOboc&t=2710s) And then the last thing I've done for today is that I… You know, so I've got about 19 or so odd pages left to read or but I've realized now I can simplify things in various ways. So first of all, k I can take to be three. And I think I'll be satisfied [understanding the] k = 3 case. These parameters which are causing a various amount of technical annoyances throughout the argument.

[45:41](https://www.youtube.com/watch?v=R1G8csiOboc&t=2741s) But I would already be satisfied understanding the case when U is trivial. In the graph theory analogy that corresponds to solving a problem just for graphs that were already regular without any partitioning. So I could see various places in the write-up where the argument would simplify, at least the notation would simplify if U was trivial.

[46:10](https://www.youtube.com/watch?v=R1G8csiOboc&t=2770s) And so I just basically asked an AI, can you condense the paper to only take k = 3 and remove all references to parameters and give me a simplified document to read? So the AI went ahead and did that. And so I have now a 12-page paper which sort of captures everything that I still need to understand.

[46:37](https://www.youtube.com/watch?v=R1G8csiOboc&t=2797s) So it's going to assume that yeah, so it's going to give me this triple of Yeah, so I have a system with a triple and a grid of copies of the system and it obeys certain axioms and including saturation which I'm just going to assume rather than use Austin's lemma to build it. And yeah, so that's the setup and then it just condensed all the other steps of the argument into this simplified setting.

[47:30](https://www.youtube.com/watch?v=R1G8csiOboc&t=2850s) And so I'm hoping that this will be an easier read and it's going to get all the way down to the analog of 5.5 which is… Okay, which has now been renumbered to 6.1 here. Okay, so my plan is now to read this new AI-generated document cross referencing with the old paper as needed. And that should give me enough of a handle to understand sort of most of the key ideas of the argument. Okay, so that is where I will stop here. Okay, so…

---

[← Part II](part-02.md) · [Series index](README.md) · [Original captions](raw/part-03.txt) · [Part IV →](part-04.md)

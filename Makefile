PDFLATEX ?= pdflatex
PYTHON ?= python3
THIRDS_FLAGS ?= -O3 -std=c++17
SOURCES := main.tex $(wildcard sections/*.tex)

.PHONY: all check check-thirds check-two-maps check-cover check-frequency check-energy
all: pythagorean-triples.pdf three-colours.pdf finite-colours.pdf Pythagorean.pdf squares.pdf layouts.pdf moving-labels.pdf adelic-lift.pdf stationary-descent.pdf procyclic.pdf concentration.pdf signed-profiles.pdf individual-inputs.pdf hyperbola.pdf rational-fields.pdf rational-mixing.pdf affine-four.pdf relative-poles.pdf conditional-overlaps.pdf matching-translates.pdf cocycle-rigidity.pdf commuting-sequences.pdf no-exact-factor.pdf entropy-returns.pdf diagonal-returns.pdf prime-coordinates.pdf thin-primes.pdf carry-returns.pdf sieved-cubes.pdf fixed-area.pdf equivariant-sums.pdf rectangle-columns.pdf opposite-intervals.pdf perfect-sums.pdf averaged-frequencies.pdf polynomial-rows.pdf sparse-prediction.pdf conditional-rows.pdf affine-displacements.pdf prime-actions.pdf short-reciprocals.pdf two-scalings.pdf translated-observations.pdf local-slope-laws.pdf weighted-displacements.pdf local-dilation.pdf linear-labels.pdf reference-points.pdf inverse-colours.pdf cover-bounds.pdf square-coefficients.pdf haar-labels.pdf norm-ratios.pdf local-slopes.pdf square-density.pdf partition-simple.pdf three-simple.pdf

Pythagorean.pdf: Pythagorean.tex
	$(MAKE) --no-print-directory build/Pythagorean.pdf
	cp build/Pythagorean.pdf $@

entropy-returns.pdf: entropy-returns.tex
	$(MAKE) --no-print-directory build/entropy-returns.pdf
	cp build/entropy-returns.pdf $@

diagonal-returns.pdf: diagonal-returns.tex
	$(MAKE) --no-print-directory build/diagonal-returns.pdf
	cp build/diagonal-returns.pdf $@

prime-coordinates.pdf: prime-coordinates.tex
	$(MAKE) --no-print-directory build/prime-coordinates.pdf
	cp build/prime-coordinates.pdf $@

thin-primes.pdf: thin-primes.tex
	$(MAKE) --no-print-directory build/thin-primes.pdf
	cp build/thin-primes.pdf $@

carry-returns.pdf: carry-returns.tex
	$(MAKE) --no-print-directory build/carry-returns.pdf
	cp build/carry-returns.pdf $@

sieved-cubes.pdf: sieved-cubes.tex
	$(MAKE) --no-print-directory build/sieved-cubes.pdf
	cp build/sieved-cubes.pdf $@

fixed-area.pdf: fixed-area.tex
	$(MAKE) --no-print-directory build/fixed-area.pdf
	cp build/fixed-area.pdf $@

equivariant-sums.pdf: equivariant-sums.tex
	$(MAKE) --no-print-directory build/equivariant-sums.pdf
	cp build/equivariant-sums.pdf $@

rectangle-columns.pdf: rectangle-columns.tex
	$(MAKE) --no-print-directory build/rectangle-columns.pdf
	cp build/rectangle-columns.pdf $@

opposite-intervals.pdf: opposite-intervals.tex
	$(MAKE) --no-print-directory build/opposite-intervals.pdf
	cp build/opposite-intervals.pdf $@

perfect-sums.pdf: perfect-sums.tex
	$(MAKE) --no-print-directory build/perfect-sums.pdf
	cp build/perfect-sums.pdf $@

averaged-frequencies.pdf: averaged-frequencies.tex
	$(MAKE) --no-print-directory build/averaged-frequencies.pdf
	cp build/averaged-frequencies.pdf $@

polynomial-rows.pdf: polynomial-rows.tex
	$(MAKE) --no-print-directory build/polynomial-rows.pdf
	cp build/polynomial-rows.pdf $@

sparse-prediction.pdf: sparse-prediction.tex
	$(MAKE) --no-print-directory build/sparse-prediction.pdf
	cp build/sparse-prediction.pdf $@

conditional-rows.pdf: conditional-rows.tex
	$(MAKE) --no-print-directory build/conditional-rows.pdf
	cp build/conditional-rows.pdf $@

affine-displacements.pdf: affine-displacements.tex
	$(MAKE) --no-print-directory build/affine-displacements.pdf
	cp build/affine-displacements.pdf $@

prime-actions.pdf: prime-actions.tex
	$(MAKE) --no-print-directory build/prime-actions.pdf
	cp build/prime-actions.pdf $@

short-reciprocals.pdf: short-reciprocals.tex
	$(MAKE) --no-print-directory build/short-reciprocals.pdf
	cp build/short-reciprocals.pdf $@

two-scalings.pdf: two-scalings.tex
	$(MAKE) --no-print-directory build/two-scalings.pdf
	cp build/two-scalings.pdf $@

translated-observations.pdf: translated-observations.tex
	$(MAKE) --no-print-directory build/translated-observations.pdf
	cp build/translated-observations.pdf $@

local-slope-laws.pdf: local-slope-laws.tex
	$(MAKE) --no-print-directory build/local-slope-laws.pdf
	cp build/local-slope-laws.pdf $@

weighted-displacements.pdf: weighted-displacements.tex
	$(MAKE) --no-print-directory build/weighted-displacements.pdf
	cp build/weighted-displacements.pdf $@

local-dilation.pdf: local-dilation.tex
	$(MAKE) --no-print-directory build/local-dilation.pdf
	cp build/local-dilation.pdf $@

linear-labels.pdf: linear-labels.tex
	$(MAKE) --no-print-directory build/linear-labels.pdf
	cp build/linear-labels.pdf $@

reference-points.pdf: reference-points.tex
	$(MAKE) --no-print-directory build/reference-points.pdf
	cp build/reference-points.pdf $@

inverse-colours.pdf: inverse-colours.tex
	$(MAKE) --no-print-directory build/inverse-colours.pdf
	cp build/inverse-colours.pdf $@

cover-bounds.pdf: cover-bounds.tex
	$(MAKE) --no-print-directory build/cover-bounds.pdf
	cp build/cover-bounds.pdf $@

square-coefficients.pdf: square-coefficients.tex
	$(MAKE) --no-print-directory build/square-coefficients.pdf
	cp build/square-coefficients.pdf $@

haar-labels.pdf: haar-labels.tex
	$(MAKE) --no-print-directory build/haar-labels.pdf
	cp build/haar-labels.pdf $@

norm-ratios.pdf: norm-ratios.tex
	$(MAKE) --no-print-directory build/norm-ratios.pdf
	cp build/norm-ratios.pdf $@

local-slopes.pdf: local-slopes.tex
	$(MAKE) --no-print-directory build/local-slopes.pdf
	cp build/local-slopes.pdf $@

square-density.pdf: square-density.tex
	$(MAKE) --no-print-directory build/square-density.pdf
	cp build/square-density.pdf $@

three-simple.pdf: three-simple.tex
	$(MAKE) --no-print-directory build/three-simple.pdf
	cp build/three-simple.pdf $@

partition-simple.pdf: partition-simple.tex
	$(MAKE) --no-print-directory build/partition-simple.pdf
	cp build/partition-simple.pdf $@

no-exact-factor.pdf: no-exact-factor.tex
	$(MAKE) --no-print-directory build/no-exact-factor.pdf
	cp build/no-exact-factor.pdf $@

commuting-sequences.pdf: commuting-sequences.tex
	$(MAKE) --no-print-directory build/commuting-sequences.pdf
	cp build/commuting-sequences.pdf $@

cocycle-rigidity.pdf: cocycle-rigidity.tex
	$(MAKE) --no-print-directory build/cocycle-rigidity.pdf
	cp build/cocycle-rigidity.pdf $@

matching-translates.pdf: matching-translates.tex
	$(MAKE) --no-print-directory build/matching-translates.pdf
	cp build/matching-translates.pdf $@

conditional-overlaps.pdf: conditional-overlaps.tex
	$(MAKE) --no-print-directory build/conditional-overlaps.pdf
	cp build/conditional-overlaps.pdf $@

relative-poles.pdf: relative-poles.tex
	$(MAKE) --no-print-directory build/relative-poles.pdf
	cp build/relative-poles.pdf $@

affine-four.pdf: affine-four.tex
	$(MAKE) --no-print-directory build/affine-four.pdf
	cp build/affine-four.pdf $@

rational-mixing.pdf: rational-mixing.tex
	$(MAKE) --no-print-directory build/rational-mixing.pdf
	cp build/rational-mixing.pdf $@

rational-fields.pdf: rational-fields.tex
	$(MAKE) --no-print-directory build/rational-fields.pdf
	cp build/rational-fields.pdf $@

hyperbola.pdf: hyperbola.tex
	$(MAKE) --no-print-directory build/hyperbola.pdf
	cp build/hyperbola.pdf $@

individual-inputs.pdf: individual-inputs.tex
	$(MAKE) --no-print-directory build/individual-inputs.pdf
	cp build/individual-inputs.pdf $@

signed-profiles.pdf: signed-profiles.tex
	$(MAKE) --no-print-directory build/signed-profiles.pdf
	cp build/signed-profiles.pdf $@

concentration.pdf: concentration.tex
	$(MAKE) --no-print-directory build/concentration.pdf
	cp build/concentration.pdf $@

procyclic.pdf: procyclic.tex
	$(MAKE) --no-print-directory build/procyclic.pdf
	cp build/procyclic.pdf $@

stationary-descent.pdf: stationary-descent.tex
	$(MAKE) --no-print-directory build/stationary-descent.pdf
	cp build/stationary-descent.pdf $@

adelic-lift.pdf: adelic-lift.tex
	$(MAKE) --no-print-directory build/adelic-lift.pdf
	cp build/adelic-lift.pdf $@

moving-labels.pdf: moving-labels.tex
	$(MAKE) --no-print-directory build/moving-labels.pdf
	cp build/moving-labels.pdf $@

layouts.pdf: layouts.tex
	$(MAKE) --no-print-directory build/layouts.pdf
	cp build/layouts.pdf $@

finite-colours.pdf: finite-colours.tex
	$(MAKE) --no-print-directory build/finite-colours.pdf
	cp build/finite-colours.pdf $@

squares.pdf: squares.tex $(wildcard squares/*.tex)
	$(MAKE) --no-print-directory build/squares.pdf
	cp build/squares.pdf $@

build/squares.pdf: $(wildcard squares/*.tex)

pythagorean-triples.pdf: $(SOURCES)
	$(MAKE) --no-print-directory build/main.pdf
	cp build/main.pdf $@

three-colours.pdf: three-colours.tex $(SOURCES)
	$(MAKE) --no-print-directory build/three-colours.pdf
	cp build/three-colours.pdf $@

build/main.pdf build/three-colours.pdf: $(SOURCES)

build/%.pdf: %.tex
	mkdir -p build
	@set -e; for round in 1 2 3; do \
	  $(PDFLATEX) -interaction=nonstopmode -halt-on-error -output-directory build $< > build/$*.out.log || \
	  { tail -50 build/$*.out.log; exit 1; }; \
	done
	@grep -E 'Warning|Overfull|Output written' build/$*.out.log

check:
	$(PYTHON) checks/rotations.py
	$(PYTHON) checks/prime_descent.py
	$(PYTHON) checks/square_signs.py
	$(PYTHON) checks/square_diagonal.py
	$(PYTHON) checks/square_rectangle.py
	$(PYTHON) checks/square_fifths.py
	$(PYTHON) checks/square_local.py

build/square-thirds: checks/square_thirds.cpp
	mkdir -p build
	$(CXX) $(THIRDS_FLAGS) $< -o $@

check-thirds: build/square-thirds checks/square_thirds.txt
	./build/square-thirds < checks/square_thirds.txt

build/square-two-maps: checks/square_two_maps.cpp
	mkdir -p build
	$(CXX) -O2 -std=c++17 $< -o $@

check-two-maps: build/square-two-maps
	./build/square-two-maps

build/square-cover: checks/square_cover.cpp
	mkdir -p build
	$(CXX) -O3 -std=c++17 $< -o $@

check-cover: build/square-cover checks/square_cover.txt
	./build/square-cover < checks/square_cover.txt

build/square-frequency: checks/square_frequency.cpp
	mkdir -p build
	$(CXX) $(THIRDS_FLAGS) $< -o $@

check-frequency: build/square-frequency checks/square_frequency.txt
	./build/square-frequency < checks/square_frequency.txt

build/square-energy: checks/square_energy.cpp
	mkdir -p build
	$(CXX) $(THIRDS_FLAGS) $< -o $@

check-energy: build/square-energy checks/square_cube_energy.txt checks/square_fourth_energy.txt checks/square_fifth_energy.txt
	./build/square-energy < checks/square_cube_energy.txt
	./build/square-energy < checks/square_fourth_energy.txt
	./build/square-energy < checks/square_fifth_energy.txt

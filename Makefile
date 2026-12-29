PDFLATEX ?= pdflatex
PYTHON ?= python3
THIRDS_FLAGS ?= -O3 -std=c++17
SOURCES := main.tex $(wildcard sections/*.tex)

.PHONY: all check check-thirds
all: pythagorean-triples.pdf three-colours.pdf finite-colours.pdf squares.pdf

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

build/square-thirds: checks/square_thirds.cpp
	mkdir -p build
	$(CXX) $(THIRDS_FLAGS) $< -o $@

check-thirds: build/square-thirds checks/square_thirds.txt
	./build/square-thirds < checks/square_thirds.txt

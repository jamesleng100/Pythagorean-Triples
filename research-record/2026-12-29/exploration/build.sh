set -e
mkdir -p build
for i in 1 2 3; do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory build main.tex >build/build.log || { tail -50 build/build.log; exit 1; }
done
grep -nE 'Warning|Overfull|underfull|Output written' build/build.log

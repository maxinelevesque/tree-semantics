# Build the bounded-Löb paper. Needs TeX Live (pdflatex, bibtex) and Python 3.
all: main.pdf
leanindex.tex check_names.lean: $(wildcard sec-*.tex) main.tex gen_leanindex.py
	python3 gen_leanindex.py
main.pdf: main.tex leanindex.tex refs.bib $(wildcard sec-*.tex)
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
# Compile every cited name against the core library. Run on CI or a machine
# with the library built (`lake build` at the root first).
check: check_names.lean
	cd ../../.. && lake env lean docs/out/preprint-lob/check_names.lean
clean:
	latexmk -C main.tex; rm -f leanindex.tex
.PHONY: all check clean

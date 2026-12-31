# Build the synthesis paper. Needs TeX Live (pdflatex, bibtex) and Python 3.
all: main.pdf
leanindex.tex check_names.lean: $(wildcard sec-*.tex) main.tex gen_leanindex.py
	python3 gen_leanindex.py
main.pdf: main.tex leanindex.tex refs.bib fig-layers.tex $(wildcard sec-*.tex)
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
clean:
	latexmk -C main.tex; rm -f leanindex.tex

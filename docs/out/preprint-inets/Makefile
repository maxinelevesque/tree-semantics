# The preprint-lob build structure, adapted to this paper.
# TeX Live and Python only for the default target. No installs or Lean build.
all: main.pdf
leanindex.tex check_names.lean name-grep.tsv: $(wildcard sec-*.tex) main.tex gen_leanindex.py
	python3 gen_leanindex.py
main.pdf: main.tex leanindex.tex refs.bib $(wildcard sec-*.tex)
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
check: check_names.lean
	cd ../../.. && lake env lean docs/out/preprint-inets/check_names.lean
clean:
	latexmk -C main.tex
	rm -f leanindex.tex name-grep.tsv
.PHONY: all check clean

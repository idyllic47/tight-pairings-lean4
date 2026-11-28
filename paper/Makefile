PDFLATEX ?= pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

.PHONY: all clean
all: tight_pairings.pdf

tight_pairings.pdf: tight_pairings.tex
	$(PDFLATEX) $(FLAGS) $<
	$(PDFLATEX) $(FLAGS) $<

clean:
	$(RM) tight_pairings.aux tight_pairings.log tight_pairings.out tight_pairings.toc tight_pairings.fls tight_pairings.fdb_latexmk tight_pairings.synctex.gz

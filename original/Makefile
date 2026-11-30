# Build the paper. If your TeX installation lacks booktabs, etoolbox or xcolor,
# point TEXINPUTS at a directory that has them, e.g.
#   make TEXINPUTS=/path/to/texmf//:
MAIN = paper
all:
	pdflatex -interaction=nonstopmode $(MAIN).tex
	bibtex $(MAIN)
	pdflatex -interaction=nonstopmode $(MAIN).tex
	pdflatex -interaction=nonstopmode $(MAIN).tex
clean:
	rm -f $(MAIN).aux $(MAIN).bbl $(MAIN).blg $(MAIN).log $(MAIN).out $(MAIN).toc

PORT ?= 8000

.DEFAULT_GOAL := build
.PHONY: build opam site serve clean

Makefile.rocq: _RocqProject
	opam exec -- rocq makefile -f _RocqProject -o Makefile.rocq

build: Makefile.rocq
	opam exec -- $(MAKE) -f Makefile.rocq

opam:
	opam exec -- dune build logics-playground.opam

site: build
	opam exec -- uv run --frozen python site/build.py

serve:
	uv run --frozen python -m http.server $(PORT) --directory _site

clean:
	-if [ -f Makefile.rocq ]; then opam exec -- $(MAKE) -f Makefile.rocq clean; fi
	$(RM) -r Makefile.rocq Makefile.rocq.conf .Makefile.coq.d _site _build

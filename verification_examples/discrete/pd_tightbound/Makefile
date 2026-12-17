ZELUC=zeluc
ZFLAGS= -verify -nodeadcode -s main
OCAMLFIND=ocamlfind
OCAMLOPT=ocamlopt
INCLUDE=-I /usr/local/include
CCLIB="-g `pkg-config --libs --cflags lcm`"
MLFLAGS=-linkpkg -package zelus 

sim: zelus-compile 

main.ml: pd_tightbound.zls
	$(ZELUC) $(ZFLAGS) pd_tightbound.zls

zelus-compile: main.ml
	$(OCAMLFIND) $(OCAMLOPT) $(MLFLAGS) -o pd_tightbound.opt pd_tightbound.ml main.ml

clean: 
	rm -f pd_tightbound.opt *.cmi *.cmx *.o *.zci main.ml pd_tightbound.ml 

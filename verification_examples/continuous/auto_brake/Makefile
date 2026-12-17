ZELUC=zeluc
ZFLAGS= -verify -nodeadcode -s main
OCAMLFIND=ocamlfind
OCAMLOPT=ocamlopt
INCLUDE=-I /usr/local/include
CCLIB="-g `pkg-config --libs --cflags lcm`"
MLFLAGS=-linkpkg -package zelus 

sim: zelus-compile 

main.ml: auto_brake.zls
	$(ZELUC) $(ZFLAGS) auto_brake.zls

zelus-compile: main.ml
	$(OCAMLFIND) $(OCAMLOPT) $(MLFLAGS) -o auto_brake.opt auto_brake.ml main.ml

clean: 
	rm -f auto_brake.opt *.cmi *.cmx *.o *.zci main.ml auto_brake.ml 

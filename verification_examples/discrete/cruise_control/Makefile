ZELUC=zeluc
ZFLAGS= -verify -nodeadcode -s main
OCAMLFIND=ocamlfind
OCAMLOPT=ocamlopt
INCLUDE=-I /usr/local/include
CCLIB="-g `pkg-config --libs --cflags lcm`"
MLFLAGS=-linkpkg -package zelus 

sim: zelus-compile 

main.ml: cruise_control.zls
	$(ZELUC) $(ZFLAGS) cruise_control.zls

zelus-compile: main.ml
	$(OCAMLFIND) $(OCAMLOPT) $(MLFLAGS) -o cruise_control.opt cruise_control.ml main.ml

clean: 
	rm -f cruise_control.opt *.cmi *.cmx *.o *.zci main.ml cruise_control.ml 

ZELUC=zeluc
ZFLAGS= -verify -nodeadcode -s main
OCAMLFIND=ocamlfind
OCAMLOPT=ocamlopt
INCLUDE=-I /usr/local/include
CCLIB="-g `pkg-config --libs --cflags lcm`"
MLFLAGS=-linkpkg -package zelus 

sim: zelus-compile 

main.ml: thermostat.zls
	$(ZELUC) $(ZFLAGS) thermostat.zls

zelus-compile: main.ml
	$(OCAMLFIND) $(OCAMLOPT) $(MLFLAGS) -o thermostat.opt thermostat.ml main.ml

clean: 
	rm -f thermostat.opt *.cmi *.cmx *.o *.zci main.ml thermostat.ml 

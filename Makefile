CXXFLAGS = -std=c++17 -O3 -Wall -Wno-unknown-pragmas -march=native -fopenmp
all: src/bin/ijam src/bin/vjam
src/bin/%: src/%.cpp src/engine.h
	@mkdir -p src/bin
	g++ $(CXXFLAGS) -o $@ $<

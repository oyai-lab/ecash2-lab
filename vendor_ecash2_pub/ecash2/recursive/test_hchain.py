import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from ecash2.recursive import test_chain
from ecash2.recursive.chain import HBIN

if __name__ == "__main__":
    test_chain.main(HBIN, "test_hchain")

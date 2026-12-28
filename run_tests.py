"""Every suite of the lab, modes 1 to 2.5 (about 2 minutes on two cores)."""
import sys, unittest, os
os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.getcwd())
s = unittest.defaultTestLoader.loadTestsFromNames(["tests.test_kernel", "tests.test_kernel_k2", "tests.test_pl10_ecash2"])
sys.exit(0 if unittest.TextTestRunner(verbosity=1).run(s).wasSuccessful() else 1)

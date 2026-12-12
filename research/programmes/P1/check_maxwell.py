"""P4, exact checks in the Carter frame. Run python -I check_maxwell.py."""
import site
site.addsitedir(site.getusersitepackages())
from itertools import product
import sympy as s

r, y, Q, beta = s.symbols("r y Q beta", real=True)
S = r**2 + y**2
D, W = r**2 - y**2, 2*r*y
X, Y = -Q*D/S**2, Q*W/S**2
F = s.Matrix([[0,X,0,0],[-X,0,0,0],[0,0,0,Y],[0,0,-Y,0]])
eta = s.diag(-1,1,1,1)
def dual(A):
    raised = eta*A*eta
    return s.Matrix(4,4,lambda i,j: sum(s.LeviCivita(i,j,k,l)*raised[k,l]
                                          for k,l in product(range(4),repeat=2))/2)
def test(label, value):
    if s.factor(value) != 0:
        raise AssertionError((label,value))
    print("PASS",label)

star = dual(F)
assert dual(star) == -F
even, odd = [(F.T * eta * T * eta).trace() for T in (F,star)]
test("Hod (16)",even+2*Q**2*(r**4-6*r**2*y**2+y**4)/S**4)
test("Lin et al. (11)",odd-8*Q**2*r*y*D/S**4)
mixed = even + beta*odd
test("mixed phase", mixed + 2*Q**2*s.re((1+s.I*beta)*(r+s.I*y)**4).expand()/S**4)
test("orientation reversal",mixed.subs(y,-y)-mixed.subs(beta,-beta))
test("uncharged",mixed.subs(Q,0))
test("static",mixed.subs(y,0)+2*Q**2/r**4)
b = s.symbols("b",nonnegative=True)
K = b+s.sqrt(1+b**2)
test("regular root",W**2+2*b*W*D-D**2-(K*W-D)*(D+W/K))
u = s.sqrt(1+K**2)-K
test("spin ratio at equality",1-u**2-2*K*u)
test("pure Maxwell",u.subs(b,0)-(s.sqrt(2)-1))
R, a = s.symbols("R a",positive=True)
test("lift from exterior",D*2*R*a-(R**2-a**2)*W-2*(r*a-R*y)*(R*r+a*y))
# Half-angle identity: if tan(2 alpha)=1/K, then 1-u^2=2 K u.
test("twice the threshold angle", 2*u/(1-u**2)-(s.sqrt(1+b**2)-b))

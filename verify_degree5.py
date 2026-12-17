from sympy import symbols, Rational as Q, Poly, cancel, factor, resultant, solve
t,a,b,c,u,h,x,z = symbols('t a b c u h x z')
J = t**2+u
S = a*t**2+b*t+c
D = 6*S*(t**3+Q(3,2)*u*t)+Q(9,4)*u**2*(a*t+b)-3*t
G = 36*S**2*J**3-36*S*J**2+12*J-S**2/3
R = Poly(cancel(48*(G-D**2)), t)
assert R.degree() <= 4
assert factor(R.nth(4)+8*a*(a*(27*u**3+2)-162*c*u**2+108*u))==0
assert factor(R.nth(3)+16*b*(a*(27*u**3+2)-81*c*u**2+54*u))==0
A = (162*c*u**2-108*u)/(27*u**3+2)
P = cancel(R.nth(0).subs(b,0)/16)
V = cancel(R.nth(2).subs({a:A,b:0})*(27*u**3+2)**2/36)
L = Poly(resultant(P,V,c),u)
assert L.LC()%5 != 0
assert [int(L.eval(i))%5 for i in range(5)] == [1,3,4,4,1]

S = (t-b)**2+3
K = (t-b-1)/2
G = (36*S**2*J**3-36*x*S*K*J**2+12*x**2*K**2*J-h*S**2/3
     +4*x**3*(1-K**3)/(3*S))
D = 6*S*(t**3+Q(3,2)*u*t)+Q(9,4)*u**2*(t-2*b)-3*x*K*t-Q(3,4)*x*u
R = Poly(cancel(48*(G-D**2)),t)
assert R.degree() <= 4
H = solve(R.nth(4),h)[0]
P = [factor(R.nth(i).subs(h,H)) for i in range(4)]
assert factor(P[2].subs(u,0)+36*x**2*(5*b**2-2*b+5))==0
W = [cancel(p.subs(x,6*u*z)/u**2) for p in P]
U = -4*(b**3+2*b**2*z+b*z**2+2*b*z+3*b-z**2)/z
assert factor(W[3]-648*z*(u-U))==0
F1 = cancel(z**2*W[1].subs(u,U)/1728)
F2 = cancel(-z**2*W[2].subs(u,U)/1296)
A2 = z**2-12*z-9
A4 = z**4+9*z**3+30*z**2+72*z+189
A6 = z**6-27*z**5-54*z**4-657*z**3-567*z**2-486*z-729
assert factor(resultant(F1,F2,b)-62208*z**22*A2*A4*A6)==0
print("Both resultant checks passed")

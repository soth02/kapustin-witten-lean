"""Check exact identities in the two-strand manuscript (Python with SymPy)."""

import sympy as sp


def assert_zero(label, expression):
    entries = list(expression) if isinstance(expression, sp.MatrixBase) else [expression]
    for index, entry in enumerate(entries):
        reduced = sp.factor(sp.cancel(entry))
        if reduced != 0:
            raise AssertionError(f"{label}, entry {index}: {reduced}")
    print(label)


def scalar_barrier():
    a, y, u, v, separation = sp.symbols("a y u v separation", nonzero=True)
    product = u * v
    h = product + a * y**2
    squares = u**2 + v**2
    laplacian = (3 * squares - separation) / product + 2 * a
    gradient_squared = 2*squares - separation + 4*a*y**2*squares/product + 4*a**2*y**2
    potential = (u**2 - y**2) * (v**2 - y**2)
    residual = -h**2/y**2 + h*laplacian - gradient_squared + potential/y**2
    claimed = y**2*(1 - 3*a**2 - a*(squares + separation)/product)
    assert_zero("barrier residual for arbitrary squared separation", residual - claimed)
    assert_zero("coincident-root model", claimed.subs({a: sp.Rational(1, 3), v: u, separation: 0}))


def local_knot_model():
    x, w, y = sp.symbols("x w y", real=True)
    x0, x1 = sp.symbols("x0 x1", real=True)
    normal = (x-x0)**2 + w**2
    other = (x-x1)**2 + w**2
    model = sp.log(y) + (sp.log(normal + y**2) + sp.log(other))/2
    residual = sum(model.diff(t, 2) for t in (x, w, y)) + normal/(y**2*(normal+y**2))
    assert_zero("local charge-one scalar with the other polynomial factor", residual)
    hlog = sp.log(other)/2
    # d arg((x-x1)+iw) = (-w dx + (x-x1) dw)/other.
    assert_zero("smooth other-root connection equals minus the phase differential",
                sp.Matrix([hlog.diff(w)-w/other, -hlog.diff(x)+(x-x1)/other]))
    change = sp.Matrix([[0, sp.I], [sp.I, 0]])
    t = sp.diag(-sp.I, sp.I)/2
    e1 = sp.Matrix([[0, -1], [1, 0]])/2
    e2 = sp.Matrix([[0, sp.I], [sp.I, 0]])/2
    assert_zero("diagonal model generator in the literature basis", change*t*change.H+t)
    assert_zero("holomorphic Higgs slot in the literature basis",
                change*(e1-sp.I*e2)*change.H-sp.Matrix([[0, 1], [0, 0]]))


def angular_blocks():
    # Half-angle coordinates keep all calculations in a rational-function field.
    t, k, lam = sp.symbols("t k lam")
    b = 2*t/(1 + t**2)
    r = (1 - t**2)/(1 + t**2)
    d = r**2
    c = sp.sqrt(2)

    def db(expression):
        return expression.diff(t)/b.diff(t)

    identity = sp.eye(4)
    principal = r*sp.Matrix([[0, 0, -1, 0], [0, 0, 0, -1],
                            [1, 0, 0, 0], [0, 1, 0, 0]])
    potential = sp.Matrix([
        [-k-1, c*r, (k-1)*b/r-r/b, c*d/b],
        [c*r, -k, c*d/b, k*b/r],
        [(k-2)*b/r-r/b, c*d/b, k, -c*r],
        [c*d/b, (k-1)*b/r, -c*r, k-1],
    ])
    # Physical orthonormal components = frame * (y0, y1, y2, y3).
    frame = sp.diag(c, r, c*r, -1)
    transformed = sp.Matrix([[1, 0, 0, 0], [0, d, (k-lam)*b, b],
                             [0, 0, 1, 0], [0, 0, -lam*b*b, 1]])
    coordinate_ode = frame.inv()*((-principal/d)*(lam*identity - potential)*frame - db(frame))
    coordinate_ode = coordinate_ode.applyfunc(sp.factor)
    # The lower left block need not vanish. Check the entire conjugation.
    first = sp.Matrix([[1-(k-1)*b*b, -d],
                       [-2*d+(lam*(lam+1)-k*(k+1))*b*b, k*b*b]])
    second = sp.Matrix([[-d, -1], [-2*d**2-k**2*b*b+lam*(lam-1)*b*b*d, 0]])
    coupling = sp.Matrix([[-(k+1+lam)*b, b],
                          [-2*b*d+lam*(k+1+lam)*b**3, (k+lam)*b-lam*b**3]])
    predicted = first.row_join(sp.zeros(2)).col_join(coupling.row_join(second))
    assert_zero("four-component conjugation, all sixteen entries",
                b*d*(db(transformed) + transformed*coordinate_ode) - predicted*transformed)

    f, fp, fpp = sp.symbols("f fp fpp")
    def total_db(expression):
        return db(expression) + expression.diff(f)*fp + expression.diff(fp)*fpp

    def sturm(m_squared, spectral):
        return -d*fpp + 2*b*fp + (m_squared/d + 2/b**2 - spectral)*f

    # Each second-component equation is compared to its scalar equation
    # after recovering the second component from the first row.
    z1 = (1-(k-1)*b*b)*f/d - b*fp
    residual = b*d*total_db(z1) - first[1, 0]*f - first[1, 1]*z1
    assert_zero("first four-component Sturm equation",
                residual - b**2*sturm((k-2)**2, lam*(lam+1)-2*k+2))
    q0, q1 = f/b, -d*fp
    residual = b*d*total_db(q1) - second[1, 0]*q0
    assert_zero("second four-component Sturm equation",
                residual - b*d*sturm(k**2, lam*(lam-1)+2))
    lf = r*fp + ((k+2)*b/r + r/b)*f
    llf = -r*total_db(lf) + ((k+3)*b/r + r/b)*lf
    assert_zero("two-component Sturm equation and spectral shift",
                llf - (lam-k)*(lam+k+1)*f - sturm((k+2)**2, lam*(lam+1)+2*(k+1)))

    # Evaluate the scalar Jacobi operator on its positive ground state by
    # its logarithmic derivatives, without introducing nonintegral powers.
    m = sp.symbols("m")
    ld = 2/b - m*b/d
    assert_zero("Sturm ground-state eigenvalue",
                -d*(db(ld)+ld**2)+2*b*ld+m*m/d+2/b**2-(m+2)*(m+3))


def green_lift():
    y, ell = sp.symbols("y ell", positive=True)
    w = sp.Function("w")(y)
    lifted = y**(ell+1)*w
    assert_zero("radial Newton-potential lift",
                (-lifted.diff(y, 2)+ell*(ell+1)*lifted/y**2)/y**(ell+1)
                + w.diff(y, 2)+(2*ell+2)*w.diff(y)/y)


def physical_fibers():
    # Form all columns from six oriented two-form rows, codivergence, and gauge.
    zero = sp.zeros(3, 1)
    axes = [sp.eye(3)[:, i] for i in range(3)]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    stars = [(2, 3, 1), (1, 3, -1), (1, 2, 1), (0, 3, 1), (0, 2, -1), (0, 1, 1)]

    def coefficient(direction=None, ux=0, uw=0, uy=0, p=0, q=0):
        connection = [zero, uw*axes[0], -ux*axes[0], zero]
        higgs = [uy*axes[0], p*axes[1]+q*axes[2], -q*axes[1]+p*axes[2], zero]
        columns = []
        for idx in range(24):
            data = [zero.copy() for _ in range(8)]
            data[idx//3] = axes[idx % 3]
            first, second = data[:4], data[4:]

            def cov(field, i, j):
                derivative = field[j] if i == direction else zero
                return derivative + connection[i].cross(field[j])

            def curl(field, i, j):
                return cov(field, i, j) - cov(field, j, i)

            rows = []
            for (i, j), (l, m, sign) in zip(pairs, stars):
                c = curl(first, i, j) - second[i].cross(higgs[j]) - higgs[i].cross(second[j])
                b = curl(second, l, m) + first[l].cross(higgs[m]) - first[m].cross(higgs[l])
                rows.append(c+sign*b)
            rows.append(-sum((cov(second, i, i) + first[i].cross(higgs[i]) for i in range(4)), zero))
            rows.append(sum((cov(first, i, i) + higgs[i].cross(second[i]) for i in range(4)), zero))
            columns.append(sp.Matrix.vstack(*rows))
        return sp.Matrix.hstack(*columns)

    principal = [coefficient(direction=i) for i in range(4)]
    normalize = principal[0].T
    spatial = [normalize*m for m in principal[1:]]
    mass = normalize*coefficient(uy=1, p=1)
    alpha = spatial[2]*mass
    if alpha.eigenvals() != {-2: 4, -1: 8, 1: 8, 2: 4}:
        raise AssertionError("Unexpected ordinary indicial multiplicities")
    for i, ki in enumerate(spatial):
        if ki.T != -ki or ki*mass != -mass*ki:
            raise AssertionError("Ordinary Clifford/potential signs")
        for j, kj in enumerate(spatial):
            if ki.T*kj + kj.T*ki != (2 if i == j else 0)*sp.eye(24):
                raise AssertionError("Spatial Clifford relation")
    if mass != mass.T:
        raise AssertionError("Ordinary potential symmetry")
    print("ordinary model Clifford identities and indicial multiplicities")

    a = lambda i, j: sp.eye(24)[:, 3*i+j]
    b = lambda i, j: sp.eye(24)[:, 12+3*i+j]
    # Positive normalizations of individual columns do not affect orthogonality.
    sectors = [
        [b(1,1)-b(2,2), b(1,2)+b(2,1)],
        [a(1,0), a(2,0), a(3,0), b(0,0), b(1,1)+b(2,2), b(1,2)-b(2,1)],
        [a(1,1)-a(2,2), a(1,2)+a(2,1), a(3,1)+b(0,2), a(3,2)-b(0,1)],
        [b(1,0), b(2,0), a(1,1)+a(2,2), a(1,2)-a(2,1), b(0,1)+a(3,2), b(0,2)-a(3,1)],
    ]
    matrices = spatial + [normalize*coefficient(**{name: 1}) for name in ("ux", "uw", "uy", "p", "q")]
    images = []
    for sector in sectors:
        basis = sp.Matrix.hstack(*sector)
        columns = sp.Matrix.hstack(*(m*basis for m in matrices)).columnspace()
        images.append(sp.Matrix.hstack(*columns))
    for j, image in enumerate(images):
        for previous in images[:j]:
            if not (image.T*previous).is_zero_matrix:
                raise AssertionError("Physical sector outputs overlap")
    print("pairwise output orthogonality of the four remaining physical sectors")


if __name__ == "__main__":
    scalar_barrier()
    local_knot_model()
    physical_fibers()
    angular_blocks()
    green_lift()

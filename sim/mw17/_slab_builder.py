"""Exact TERM/CYCLE constructors from pinned278, without its old growth loop."""
def build(n, cycle):
    faces = {}
    def add(name, N='0', E='0', S='0', W='0'):
        assert name not in faces
        faces[name] = {'N': N, 'E': E, 'S': S, 'W': W}

    add('seed', W='s0')
    add('W0', N='s1', E='s0')
    add('W1', N='s2', S='s1')
    add('W2', N='s3', S='s2')
    add('W3', N='a0', S='s3')

    gate_count = n if cycle else n + 1
    for i in range(gate_count):
        east = 'g%d_0' % i if (cycle or i < n) else '0'
        add('S%d' % i, E=east, S='a%d' % i)

    for i in range(n):
        nxt = (i + 1) % n if cycle else i + 1
        g = ['g%d_%d' % (i, j) for j in range(8)]
        add('T1_%d' % i, E=g[1], W=g[0])
        add('T2_%d' % i, S=g[2], W=g[1])
        add('D_%d' % i, N=g[2], W=g[3])
        add('L_%d' % i, E=g[3], S=g[4])
        add('V_%d' % i, N=g[4], E=g[5])
        add('E1_%d' % i, E=g[6], W=g[5])
        add('E2_%d' % i, N=g[7], W=g[6])
        add('U_%d' % i, N='a%d' % nxt, S=g[7])

    seed = {(1, -1): 'seed', (0, -1): 'W0', (0, 0): 'W1',
            (0, 1): 'W2', (0, 2): 'W3'}
    return faces, seed

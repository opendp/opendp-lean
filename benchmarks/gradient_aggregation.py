"""Public-data experiment; not a certified private backend."""
import statistics
import time
import torch


def clipped_sum_formula(x, y, w, bound):
    g = (x @ w - y).unsqueeze(-1) * x
    return (g * (bound / g.norm(dim=-1, keepdim=True).clamp_min(bound))).sum(dim=0)


def clipped_sum_autodiff(x, y, w, bound):
    def loss(w, row, label):
        return 0.5 * (row @ w - label).square()
    g = torch.func.vmap(torch.func.grad(loss), in_dims=(None, 0, 0))(w, x, y)
    return (g * (bound / g.norm(dim=-1, keepdim=True).clamp_min(bound))).sum(dim=0)


def main():
    torch.set_num_threads(1)
    torch.manual_seed(42)
    n, d, bound = 100_000, 32, 1.0
    x, y, w = torch.randn(n, d), torch.randn(n), torch.randn(d)
    ref = clipped_sum_formula(x.double(), y.double(), w.double(), bound)
    for fn in (clipped_sum_formula, clipped_sum_autodiff):
        fn(x, y, w, bound)
        samples = []
        for _ in range(5):
            start = time.perf_counter()
            value = fn(x, y, w, bound)
            samples.append((time.perf_counter() - start) * 1000)
        error = (value.double() - ref).norm().item()
        assert torch.allclose(value.double(), ref, rtol=1e-5, atol=1e-3)
        print(f'{fn.__name__}: median {statistics.median(samples):.3f} ms, observed L2 error {error:.6g}')
    # This is an empirical check for public data, not a sensitivity proof.
    neighbor = clipped_sum_formula(x[:-1], y[:-1], w, bound)
    print('observed deletion difference:', (clipped_sum_formula(x, y, w, bound)-neighbor).norm().item())
    print('torch', torch.__version__, 'CPU, one thread')


if __name__ == '__main__':
    main()

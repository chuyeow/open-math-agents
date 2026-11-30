// Independently trace the entire row. Enumerate the primes downward at each
// step, using a linear sieve and a visited array. No suffixes are reused.
#include <algorithm>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <vector>

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    int limit = 0;
    std::vector<int> starts;
    for (int i = 1; i < argc; ++i) {
        int n;
        const char* end = argv[i] + std::strlen(argv[i]);
        auto parsed = std::from_chars(argv[i], end, n);
        if (parsed.ec != std::errc() || parsed.ptr != end || n < 1 || n > 100000000) return 2;
        starts.push_back(n);
        limit = std::max(limit, n);
    }
    std::vector<bool> composite(2*limit + 1);
    std::vector<int> primes;
    for (int t = 2; t <= 2*limit; ++t) {
        if (!composite[t]) primes.push_back(t);
        for (int p : primes) {
            if (p > 2*limit/t) break;
            composite[t*p] = true;
            if (t%p == 0) break;
        }
    }
    for (int n : starts) {
        std::vector<bool> visited(n+1);
        int tip = n, count = 1, highest = n-1;
        visited[n] = true;
        while (count < n) {
            while (highest > 0 && visited[highest]) --highest;
            auto it = std::upper_bound(primes.begin(), primes.end(), tip+highest);
            int next = 0;
            while (it != primes.begin()) {
                int v = *(--it) - tip;
                if (v < 1) break;
                if (!visited[v]) { next = v; break; }
            }
            if (!next) break;
            visited[next] = true;
            tip = next;
            ++count;
        }
        std::printf("direct start=%d visited=%d last=%d\n", n, count, tip);
        std::fflush(stdout);
        if (count != n) return 1;
    }
}

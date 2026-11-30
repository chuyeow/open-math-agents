// Verify rows in ascending order. Only exact equalities may reuse an earlier row.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

using Word = std::uint64_t;
int highest_bit(Word word) { return 63 - __builtin_clzll(word); }

struct State {
    int tip = 0;
    Word low = 0, high = 0;

    bool operator==(const State& other) const {
        return tip == other.tip && low == other.low && high == other.high;
    }
};

Word mix(Word x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

std::size_t slot(State key) {
    return (mix(key.tip) ^ mix(key.low) ^ mix(key.high)) & ((1u << 20) - 1);
}

Word shifted_word(const std::vector<Word>& bits, int from) {
    int w = from / 64, shift = from % 64;
    Word out = bits[w] >> shift;
    if (shift) out |= bits[w + 1] << (64 - shift);
    return out;
}

bool trial_prime(int n) {
    if (n < 2) return false;
    for (int d = 2; d <= n/d; ++d) if (n % d == 0) return false;
    return true;
}

bool reference_prefix(int n, const std::vector<int>& trace) {
    std::vector<bool> seen(n+1);
    seen[n] = true;
    int x = n;
    for (int j = 1; j < n; ++j) {
        int y = n-1;
        while (y && (seen[y] || !trial_prime(y+x))) --y;
        if (!y || (j < int(trace.size()) && trace[j] != y)) return false;
        seen[y] = true;
        x = y;
    }
    return true;
}

// Finish only those first-neighbor tests which a count at the first smaller
// entry could not settle. The input bitmap is the state just after visiting x.
bool first_neighbor_test(int v, int x, int high, int lower_demand,
                         const std::vector<Word>& unused, const std::vector<Word>& primes) {
    std::vector<Word> free(unused.begin(), unused.begin() + (high / 64 + 1));
    int word = int(free.size())-1;
    auto prime = [&](int a) { return (primes[a/64] >> (a%64)) & 1; };
    bool at_neighbor = false;
    while (x != v) {
        if (x < v && prime(x+v)) { at_neighbor = true; break; }
        while (word >= 0 && !free[word]) --word;
        int y = 0;
        for (int w = word; w >= 0; --w) {
            Word options = free[w] & shifted_word(primes,64*w+x);
            if (options) { y = 64*w + highest_bit(options); break; }
        }
        if (!y) break;
        free[y/64] ^= Word(1) << (y%64);
        x = y;
    }
    if (x == v) return true;
    int upper = 0, fresh_neighbors = int(at_neighbor);
    for (int w = 0; w <= word; ++w) {
        Word values = free[w];
        while (values) {
            int u = 64*w + __builtin_ctzll(values);
            values &= values-1;
            upper += u > v && (u%2 == v%2);
            fresh_neighbors += u != v && prime(u+v);
        }
    }
    return upper < lower_demand && (prime(v+1) || upper+1 < fresh_neighbors);
}

// Match the largest remaining vertex with its largest available neighbor.
// A full interval starting at 1 or 2 with even size is covered by interval_paired.
bool canonical_pairs(std::vector<Word>& free, const std::vector<Word>& primes,
                     int ceiling, int size, int lower_bound) {
    std::vector<int> consumed;
    int w = ceiling/64;
    bool paired = true;
    while (size > 0) {
        while (!free[w]) --w;
        int x = 64*w + highest_bit(free[w]);
        if (x == lower_bound + size - 1) break;
        free[w] ^= Word(1) << (x%64);
        consumed.push_back(x);
        int y = 0;
        for (int j = w; j >= 0; --j) {
            Word options = free[j] & shifted_word(primes,64*j+x);
            if (options) { y = 64*j + highest_bit(options); break; }
        }
        if (!y) { paired = false; break; }
        free[y/64] ^= Word(1) << (y%64);
        consumed.push_back(y);
        size -= 2;
    }
    for (int z : consumed) free[z/64] |= Word(1) << (z%64);
    return paired;
}

bool both_pairings(std::vector<Word>& free, const std::vector<Word>& primes,
                   int tip, int high, int remaining) {
    if (tip == 1) return remaining == 0;
    bool odd = (remaining+1)%2;
    free[tip/64] ^= Word(1) << (tip%64);
    if (odd) free[0] ^= 2;
    bool opening = canonical_pairs(free,primes,std::max(tip,high),remaining+1-odd,1+odd);
    if (odd) free[0] ^= 2;
    free[tip/64] ^= Word(1) << (tip%64);
    if (!odd) free[0] ^= 2;
    bool waiting = canonical_pairs(free,primes,high,remaining-!odd,1+!odd);
    if (!odd) free[0] ^= 2;
    return opening && waiting;
}

int main(int argc, char** argv) {
    const bool check_lower = argc == 3 && std::strcmp(argv[2],"--lower-neighbors") == 0;
    const bool check_pairs = argc == 3 && std::strcmp(argv[2],"--pairings") == 0;
    const bool check_reserve = argc == 3 && std::strcmp(argv[2],"--prime-reserve") == 0;
    if (argc != 2 && !check_lower && !check_pairs && !check_reserve) return 2;
    int limit = std::atoi(argv[1]);
    if (limit < 1 || limit > 100000000) return 2;
    std::vector<bool> sieve(2*limit + 1, true);
    sieve[0] = sieve[1] = false;
    for (int p = 2; p <= (2*limit)/p; ++p) {
        if (sieve[p]) for (int j = p*p; j <= 2*limit; j += p) sieve[j] = false;
    }
    std::vector<Word> primes(sieve.size()/64+3), unused(limit/64+4);
    for (int p = 2; p <= 2*limit; ++p) {
        if (sieve[p]) primes[p/64] |= Word(1) << (p%64);
    }
    std::vector<int> ranks;
    if (check_lower || check_reserve) {
        ranks.resize(primes.size()+1);
        for (std::size_t i = 0; i < primes.size(); ++i)
            ranks[i+1] = ranks[i] + __builtin_popcountll(primes[i]);
    }
    auto below = [&](int t) {
        return ranks[t/64] + __builtin_popcountll(primes[t/64] & ((Word(1) << (t%64))-1));
    };
    long long reserve_checks = 0;
    int smallest_margin = limit + 1;
    int largest_loose = 0, witness_n = 0;
    long long crossings = 0, loose = 0, probed = 0;
    std::vector<State> cache(1u << 20), pending;
    std::vector<int> trace;
    long long exact = 0, ordinary = 0, moves = 0;
    int worst = 0, worst_start = 0;
    for (int n = 1; n <= limit; ++n) {
        if (n > 1) unused[(n-1)/64] |= Word(1) << ((n-1)%64);
        trace.assign(1, n);
        pending.clear();
        int x = n, floor = n, left = n-1, ceiling_word = (n-1)/64;
        while (left) {
            while (!unused[ceiling_word]) --ceiling_word;
            const int high = 64*ceiling_word + highest_bit(unused[ceiling_word]);
            if (x < n && x == left+1 && high == left) { ++ordinary; break; }
            if (check_pairs && !both_pairings(unused,primes,x,high,left)) {
                std::fprintf(stderr,"pairing failure n=%d tip=%d remaining=%d\n",n,x,left);
                return 5;
            }
            if (x < floor) {
                if (check_reserve) {
                    // Before the first smaller entry, the remaining count of each
                    // parity is exact. It only decreases up to the first neighbor.
                    // Within one parity the slot count decreases with v, whereas
                    // root+1-pi(root) never decreases. Check the first v of each.
                    for (int parity = 0; parity < 2; ++parity) {
                        int v = std::max(x+1,512);
                        if ((v%2) != parity) ++v;
                        if (v >= floor) continue;
                        int earlier = int(trace.size()) - 1;
                        int visited = (earlier + int(n%2 == parity))/2;
                        int slots = (n+parity)/2 - visited - (v+parity)/2;
                        int root = int(std::sqrt(2*v));
                        while ((root+1LL)*(root+1) <= 2*v) ++root;
                        while (1LL*root*root > 2*v) --root;
                        int reserve = root+1-below(root+1);
                        int time_margin = reserve + earlier/2 - ((n-v)/2+1);
                        int margin = std::min(time_margin,reserve-(slots+1));
                        ++reserve_checks;
                        smallest_margin = std::min(smallest_margin,margin);
                        if (margin <= 0) {
                            std::fprintf(stderr,"reserve failure n=%d v=%d slots=%d reserve=%d\n",
                                         n,v,slots,reserve);
                            return 6;
                        }
                    }
                }
                if (check_lower) {
                    // x just became the first entry below each such v. The earlier
                    // history contains trace.size()-1 entries, beginning with n.
                    int earlier = int(trace.size())-1;
                    crossings += floor-x-1;
                    // The preceding prefix still had x-1 smaller fresh numbers.
                    // At most left+1-x numbers above any tested v were available.
                    if (x+1 < floor && below(2*x+2)-below(floor) <= left+2-x) {
                        for (int v = x+1; v < floor; ++v) {
                            int used = (earlier + int((n%2)==(v%2)))/2;
                            int slots = (n+(v%2))/2-used-(v+(v%2))/2;
                            int demand = below(2*v)-below(v+1);
                            if (demand <= slots+1) {
                                ++probed;
                                if (!first_neighbor_test(v,x,high,demand,unused,primes)) {
                                    std::fprintf(stderr,"first-neighbor test failed for n=%d v=%d at x=%d\n",n,v,x);
                                    return 4;
                                }
                            }
                            if (demand <= slots) {
                                ++loose;
                                if (v > largest_loose) {
                                    largest_loose = v;
                                    witness_n = n;
                                    std::printf("new_unresolved_threshold=%d n=%d demand=%d slots=%d\n",
                                                v,n,demand,slots);
                                }
                            }
                        }
                    }
                }
                floor = x;
                // All positive vertices below x are fresh. The upper part is recorded in full.
                if (high < x+128) {
                    State key{x, shifted_word(unused,x), shifted_word(unused,x+64)};
                    if (cache[slot(key)] == key) { ++exact; break; }
                    pending.push_back(key);
                }
            }
            int y = 0;
            for (int w = ceiling_word; w >= 0; --w) {
                Word legal = shifted_word(primes,64*w+x) & unused[w];
                if (legal) { y = 64*w + highest_bit(legal); break; }
            }
            if (!y) {
                std::fprintf(stderr,"stalled n=%d tip=%d remaining=%d\n",n,x,left);
                return 1;
            }
            unused[y/64] ^= Word(1) << (y%64);
            trace.push_back(y);
            x = y;
            --left;
        }
        if (n <= 500 && !reference_prefix(n,trace)) return 3;
        // Install after this row has been certified, so all cache hits refer to earlier starts.
        for (State key : pending) cache[slot(key)] = key;
        for (std::size_t i = 1; i < trace.size(); ++i) {
            int v = trace[i];
            unused[v/64] |= Word(1) << (v%64);
        }
        const int count = int(trace.size())-1;
        moves += count;
        if (count > worst) { worst = count; worst_start = n; }
        if (n % 1000000 == 0 || n == limit) {
            std::printf("through=%d moves=%lld ordinary_restarts=%lld other_exact_matches=%lld longest=%d at=%d\n",
                        n,moves,ordinary,exact,worst,worst_start);
            if (check_lower)
                std::printf("skipped_thresholds=%lld weak_bound_ties_or_worse=%lld largest=%d at=%d first_neighbor_probes=%lld\n",
                            crossings,loose,largest_loose,witness_n,probed);
            if (check_reserve)
                std::printf("reserve tests=%lld smallest positive margin=%d\n",reserve_checks,
                            reserve_checks ? smallest_margin : 0);
            std::fflush(stdout);
        }
    }
}

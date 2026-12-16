% SUPEROPT examples: recurrences and sums that have exact polynomial closed forms.
% MNN Detlog replaces each with the cheapest proved expression found by an exhaustive
% search by cost (rule SUPEROPT), guarded by integer/1 with the original as fallback.

% 0 + 1 + ... + N
sumto(0, 0).
sumto(N, S) :- N > 0, N1 is N - 1, sumto(N1, S1), S is S1 + N.

% 1^2 + ... + N^2
sumsq(0, 0).
sumsq(N, S) :- N > 0, N1 is N - 1, sumsq(N1, S1), S is S1 + N * N.

% 1^3 + ... + N^3
sumcubes(0, 0).
sumcubes(N, S) :- N >= 1, N1 is N - 1, sumcubes(N1, S1), S is N * N * N + S1.

% odd numbers: 1 + 3 + ... + (2N - 1) = N^2, starting from base 1 -> 1
odds(1, 1).
odds(N, S) :- N > 1, N1 is N - 1, odds(N1, S1), S is S1 + 2 * N - 1.

% a linear recurrence with a non-zero base value
steps(2, 10).
steps(N, S) :- 2 < N, N1 is N - 1, steps(N1, S1), S is S1 + 3.

% sums over between/3, as Loop2 writes them
range_sum(L, H, S) :- aggregate_all(sum(I), between(L, H, I), S).
range_sq(L, H, S) :- findall(Q, (between(L, H, I), Q is I * I), Qs), sum_list(Qs, S).
tri_sum(N, S) :- aggregate_all(sum(I * (I + 1)), between(1, N, I), S).

% not superoptimised: the step is not an added polynomial
fact(0, 1).
fact(N, F) :- N > 0, N1 is N - 1, fact(N1, F1), F is N * F1.

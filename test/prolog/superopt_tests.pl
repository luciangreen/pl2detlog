/*  superopt_tests.pl -- tests of rule SUPEROPT (examples/sums.pl)

    swipl test/prolog/superopt_tests.pl            % 200 cases + proof checks, against superopt_ios.txt
    swipl test/prolog/superopt_tests.pl --record   % run them and write superopt_ios.txt again

    Each case runs in all three forms (Prolog, Detlog, Detlog MNN), each in a fresh process,
    and passes when the three agree and the output is the recorded one.  The proof checks
    re-derive each closed form's base case and step identity independently of the search,
    and check that a wrong closed form is rejected.
*/

:- initialization(main, main).

:- prolog_load_context(directory, D),
   atomic_list_concat([D, '/../../prolog/pl2detlog'], M),
   use_module(M),
   nb_setval(test_dir, D).

cases(Cs) :-
    findall(Q, ( between(0, 39, N), format(atom(Q), 'sumto(~w, S)', [N]) ), A),
    findall(Q, ( between(-5, 24, N), format(atom(Q), 'sumsq(~w, S)', [N]) ), B),
    findall(Q, ( between(0, 19, N), format(atom(Q), 'sumcubes(~w, S)', [N]) ), C),
    findall(Q, ( between(0, 19, N), format(atom(Q), 'odds(~w, S)', [N]) ), D),
    findall(Q, ( between(0, 19, N), format(atom(Q), 'steps(~w, S)', [N]) ), E),
    findall(Q, ( between(1, 30, I), L is I mod 7 - 3, H is I - 10,
                 format(atom(Q), 'range_sum(~w, ~w, S)', [L, H]) ), F),
    findall(Q, ( between(1, 20, I), L is 2 - I mod 5, H is I * 3 - 20,
                 format(atom(Q), 'range_sq(~w, ~w, S)', [L, H]) ), G),
    findall(Q, ( between(-2, 17, N), format(atom(Q), 'tri_sum(~w, S)', [N]) ), H),
    append([A, B, C, D, E, F, G, H], Cs).

proof_checks(Ok) :-
    findall(Name, ( proof_case(Name, B0, V0, Step, S1, N, Closed),
                    \+ pl2detlog_so_verify(B0, V0, Step, S1, N, Closed) ), Bad1),
    findall(Name, ( wrong_case(Name, B0, V0, Step, S1, N, Closed),
                    pl2detlog_so_verify(B0, V0, Step, S1, N, Closed) ), Bad2),
    (   Bad1 == [], Bad2 == []
    ->  Ok = true, format("proof checks: 6 closed forms verified, 4 wrong ones rejected~n")
    ;   Ok = false, format("FAIL proof checks: not verified ~w, wrongly accepted ~w~n", [Bad1, Bad2])
    ).

proof_case(sumto, 0, 0, S1 + N, S1, N, (N + 1) * N // 2).
proof_case(sumsq, 0, 0, S1 + N * N, S1, N, (N + N * (N * (N + (N + 3)))) // 6).
proof_case(sumcubes, 0, 0, N * N * N + S1, S1, N, ((N + 2) * N + 1) * N * N // 4).
proof_case(odds, 1, 1, S1 + 2 * N - 1, S1, N, N * N).
proof_case(steps, 2, 10, S1 + 3, S1, N, 3 * N + 4).
proof_case(textbook_sumsq, 0, 0, S1 + N * N, S1, N, N * (N + 1) * (2 * N + 1) // 6).

wrong_case(sumto_off_by_one, 0, 0, S1 + N, S1, N, N * (N - 1) // 2).
wrong_case(sumsq_wrong_divisor, 0, 0, S1 + N * N, S1, N, N * (N + 1) * (2 * N + 1) // 3).
wrong_case(odds_wrong_base, 1, 1, S1 + 2 * N - 1, S1, N, N * N + 1).
wrong_case(steps_wrong_slope, 2, 10, S1 + 3, S1, N, 2 * N + 6).

main(Argv) :-
    nb_getval(test_dir, D),
    atomic_list_concat([D, '/superopt_ios.txt'], IOs),
    atomic_list_concat([D, '/../../examples/sums.pl'], Src0), absolute_file_name(Src0, Src),
    atomic_list_concat([D, '/../../.pl2detlog_superopt_tmp'], Tmp0), absolute_file_name(Tmp0, Tmp),
    ( exists_directory(Tmp) -> true ; make_directory(Tmp) ),
    atomic_list_concat([Tmp, '/sums.pl'], Path),
    read_file_to_string(Src, Str, []),
    setup_call_cleanup(open(Path, write, O), write(O, Str), close(O)),
    cases(Cs), length(Cs, Total),
    findall(Line, ( nth1(I, Cs, Q), run_case(Path, I, Q, Line) ), Lines),
    proof_checks(POk),
    (   memberchk('--record', Argv)
    ->  setup_call_cleanup(open(IOs, write, S), forall(member(L, Lines), format(S, "~s~n", [L])), close(S)),
        include(failed, Lines, Bad), length(Bad, NB),
        format("recorded ~w cases in ~w~n", [Total, IOs]),
        ( NB =:= 0, POk == true -> halt(0) ; halt(1) )
    ;   read_file_to_string(IOs, OS, []), split_string(OS, "\n", "", Old0), exclude(==(""), Old0, Old),
        aggregate_all(count, ( member(L, Lines), ( \+ memberchk(L, Old) ; failed(L) ),
                               format("FAIL: ~s~n", [L]) ), Fails),
        Pass is Total - Fails,
        format("~w/~w cases pass~n", [Pass, Total]),
        ( Fails =:= 0, POk == true -> halt(0) ; halt(1) )
    ).

run_case(Path, I, Q, Line) :-
    format(atom(TQ), 'forall(~w, (print(S), nl))', [Q]),
    catch(pl2detlog_check(Path, [query(TQ), budget(0.0), quiet(true)], Rs), E,
          ( Rs = [], print_message(error, E) )),
    (   Rs = [r(prolog, _, _, P, _)|Others], forall(member(r(_, _, _, X, _), Others), X == P)
    ->  V = agree ; V = 'DIFFERENT', ( Rs = [r(_, _, _, P, _)|_] -> true ; P = none )
    ),
    format(string(Line), "~w ~q => ~q ~w", [I, Q, P, V]),
    format("~s~n", [Line]), flush_output.

failed(L) :- sub_string(L, _, _, _, "DIFFERENT").

(* RRBA7_2087.v — 1 machine-checked BB(7) RRBA proofs (shard 2087) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2087_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LA1RD_0LF0LE_0LG1LD_0RB1RC_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_274.v — 1 machine-checked BB(7) RRBA proofs (shard 274) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RE1 mir=False *)
Lemma rrba_274_00 : ~halts (TM_from_str "1RB1LD_1LC---_1LA1RC_0LE0LA_1RF0LG_0RF1RB_0LD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 40000%N). vm_cast_no_check (eq_refl true). Qed.

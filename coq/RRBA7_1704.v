(* RRBA7_1704.v — 1 machine-checked BB(7) RRBA proofs (shard 1704) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1704_00 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LD0LA_1LG1LF_0LA1LC_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

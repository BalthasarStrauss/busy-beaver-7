(* RRBA7_2273.v — 1 machine-checked BB(7) RRBA proofs (shard 2273) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2273_00 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_0RE1RD_1LF0LB_0LF0LG_1RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

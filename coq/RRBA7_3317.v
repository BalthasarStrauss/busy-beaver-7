(* RRBA7_3317.v — 1 machine-checked BB(7) RRBA proofs (shard 3317) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3317_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LF0LE_1LF0LD_1RG1LD_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

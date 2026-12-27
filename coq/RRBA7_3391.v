(* RRBA7_3391.v — 1 machine-checked BB(7) RRBA proofs (shard 3391) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3391_00 : ~halts (TM_from_str "1RB0RD_1LC0LA_1RD0LC_0RE1LF_1LB1RA_1RG0RB_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

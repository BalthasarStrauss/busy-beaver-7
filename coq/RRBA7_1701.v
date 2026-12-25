(* RRBA7_1701.v — 1 machine-checked BB(7) RRBA proofs (shard 1701) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1701_00 : ~halts (TM_from_str "1RB1LF_0LC0LB_1LD1LA_1RE0LG_0RF0LF_1LB1RD_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

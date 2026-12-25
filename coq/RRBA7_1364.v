(* RRBA7_1364.v — 1 machine-checked BB(7) RRBA proofs (shard 1364) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1364_00 : ~halts (TM_from_str "1RB0RG_0LC0LB_---1LD_0RE0LD_0LF1RD_1RG1LF_1LF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

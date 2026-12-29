(* RRBA7_3746.v — 1 machine-checked BB(7) RRBA proofs (shard 3746) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3746_00 : ~halts (TM_from_str "1RB---_0LC0RG_0RA1RD_1LE0LG_0RB0LF_1LD1RC_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

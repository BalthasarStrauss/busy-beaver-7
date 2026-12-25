(* RRBA7_1504.v — 1 machine-checked BB(7) RRBA proofs (shard 1504) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1504_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LC0RD_0LE---_0LE1LA_0RG0RB_1LD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

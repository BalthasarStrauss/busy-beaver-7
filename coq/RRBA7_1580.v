(* RRBA7_1580.v — 1 machine-checked BB(7) RRBA proofs (shard 1580) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1580_00 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LC0LD_0LF0LE_0LB0LC_0RG0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

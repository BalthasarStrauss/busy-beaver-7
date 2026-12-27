(* RRBA7_3392.v — 1 machine-checked BB(7) RRBA proofs (shard 3392) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3392_00 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RF1LD_1RC0RB_1LB1LG_1RA0RF_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

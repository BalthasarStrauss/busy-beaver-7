(* RRBA7_2029.v — 1 machine-checked BB(7) RRBA proofs (shard 2029) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2029_00 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RF1RD_1LE1RD_0LC0LE_0RA1RC_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

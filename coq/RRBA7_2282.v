(* RRBA7_2282.v — 1 machine-checked BB(7) RRBA proofs (shard 2282) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2282_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE0LD_0LB0LG_1RB1LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

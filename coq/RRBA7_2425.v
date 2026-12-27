(* RRBA7_2425.v — 1 machine-checked BB(7) RRBA proofs (shard 2425) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2425_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RB_1RF1LE_1LD0LE_1RG0RF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

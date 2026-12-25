(* RRBA7_1825.v — 1 machine-checked BB(7) RRBA proofs (shard 1825) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1825_00 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LC_1LE0RF_1RC1LC_0RD1RG_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

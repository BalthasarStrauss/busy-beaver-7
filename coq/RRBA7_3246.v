(* RRBA7_3246.v — 1 machine-checked BB(7) RRBA proofs (shard 3246) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3246_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1LC_1LE0RC_1LA0LE_1RG0RF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

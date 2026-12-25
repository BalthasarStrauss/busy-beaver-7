(* RRBA7_956.v — 5 machine-checked BB(7) RRBA proofs (shard 956) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_956_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_1LE1RE_---0RF_0RB1RG_0RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_956_01 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB---_1RF0LA_0LD1LE_0RG0RF_1RB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_956_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE---_1LF0LC_1LG0LD_1LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_956_03 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RB_0RG---_0LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_956_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_1LE1RC_0LB0LG_1RC---_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

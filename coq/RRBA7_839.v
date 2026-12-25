(* RRBA7_839.v — 5 machine-checked BB(7) RRBA proofs (shard 839) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_839_00 : ~halts (TM_from_str "1RB1RF_0LC1RG_---0RD_1RE1RB_1LA0RF_1LG0LA_1RC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_839_01 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE0RA_1LC0LE_1LG0RD_1RG1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_839_02 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LE0RD_1RE1LB_0RB1RD_0RC0LG_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_839_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RB_0RE1RB_1LD1RC_0LG1LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_839_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LA_1LE0LC_1LA0LF_0RD---_0RE1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

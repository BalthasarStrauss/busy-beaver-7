(* RRBA7_2917.v — 5 machine-checked BB(7) RRBA proofs (shard 2917) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2917_00 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RE1LD_1RE0LF_---1RA_0LF1LC_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2917_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1LA_1RE0LF_0RB0RD_0LA0RB_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2917_02 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD1LB_1RE1RG_0LF1LB_0RB1LD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2917_03 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LE1LD_1LB0RG_1RF0RA_0LG1RE_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2917_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_0RC1RE_1RF0LA_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

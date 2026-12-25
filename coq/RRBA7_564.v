(* RRBA7_564.v — 14 machine-checked BB(7) RRBA proofs (shard 564) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_564_00 : ~halts (TM_from_str "1RB1RD_1LC0LE_---0RD_1LE0RD_1RA0LF_0RF1LG_1LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_01 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LG_0RB0LE_0RE1LF_1LC0LD_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_02 : ~halts (TM_from_str "1RB0RC_1LA1RE_---1LD_0LB1LE_1LF0RA_1RG0LE_0RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_03 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_0RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_04 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0RD_0RE---_1LD1LF_0RG1LA_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_05 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0RG---_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LG_0LE0RB_0LF0RD_1RA---_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_07 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RB0LD_0LE---_0RE1RF_1LG1RB_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_08 : ~halts (TM_from_str "1RB0RB_1LC---_0RE1LD_1RE0LC_1RF1RD_0RA0RG_0LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_1RE0LC_1LE1RD_1LG1LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_10 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_0LE0RF_1RF1LC_0RA---_0LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_11 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RA_1LE1RF_0RD0LA_0RG1LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1LA_1LB1RG_0LA1LC_1LA1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_564_13 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0LE_1LC1RA_0LF0RG_1RF1LD_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

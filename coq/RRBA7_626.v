(* RRBA7_626.v — 21 machine-checked BB(7) RRBA proofs (shard 626) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_626_00 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RA0RB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_01 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_0LD1LE_1LF0LC_1LG1LB_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_0LC0LE_1LD0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_03 : ~halts (TM_from_str "1RB1RB_0RC1RB_1LD0LF_1LE---_0RA1LC_1LG0LE_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_04 : ~halts (TM_from_str "1RB---_1LC1RF_0RE1LD_0LE0RC_0RA0LG_1RA1RE_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_05 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LE_0LG1LB_1RF1LA_1LG0RF_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_06 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD1RC_1LE1LF_1RE1RC_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_07 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1RC_1LE1LA_1RB1LD_0LG0LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_0RE1LG_0LF0LC_1RA---_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LA1LE_1LC0LF_0LB0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0RF_1LE0LA_---1LA_1LG0LG_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_11 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1RG_1LE0LB_---1LF_0LG0LA_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_12 : ~halts (TM_from_str "1RB1LB_1LC1RC_1LE0LD_1LA0RA_0RF1LA_1RB0RG_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RF1LD_1RB0LE_0LC1RB_0RF0RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RB_1LE0RE_0RA1LF_0LA1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_15 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1LD_1RE0RB_1LC0RB_0LD1LE_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_16 : ~halts (TM_from_str "1RB---_1LC1RC_1RF1RD_1RC0LE_0RF1LD_1LE1RG_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_17 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE0RC_1LG1LA_1RB0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_18 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LF1RD_1RE0LA_1RC0RC_0RB0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_19 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LB1RC_1LB0LE_0LA1LF_1LG0LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_626_20 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RA1RD_0LA1RE_1LA---_1RG0LC_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

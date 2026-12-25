(* RRBA7_828.v — 27 machine-checked BB(7) RRBA proofs (shard 828) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_828_00 : ~halts (TM_from_str "1RB1RC_0RC1LG_0RD1LE_1LC1RD_0LF0RB_0LA---_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_01 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RB1RA_1RG0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RA_1LF0LE_1LD1LD_0RC1RG_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RD_1LE1RG_0RC1LA_0RG0LE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_04 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LC0LD_1RG0LE_1LF1RC_0RA0RC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_05 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LD1LD_0LE---_1LF0RG_1LA0LC_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_06 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LC_0RE0LF_1LF0RB_1LG1LE_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LF0LE_1RC0RG_1LB0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RG_1LE0LC_0LF1RF_1RF0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD---_0LE0RG_0RC1LF_0RB1LA_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_10 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RD0RC_1RE1RC_1LA0RB_---0LB_1RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_11 : ~halts (TM_from_str "1RB1RB_1LC0LC_0RD1LB_0RE1RD_1RF1RF_1RA0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_12 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF0RG_1LD0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_---1LA_0RF1LA_1RF0RB_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_14 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD---_1RE1LE_1LF0RG_0LG1LD_1LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_15 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LB_1LB1RA_---1RF_0LG1RB_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_16 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LD0RD_1LE0RA_1LF1LC_0LA1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_17 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RA_1LE1LG_0LA1LF_0RB---_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_18 : ~halts (TM_from_str "1RB---_1LC1RE_0RF1LD_1RE0LC_1RF1RD_1RG1RB_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_19 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LB1LA_1RE0RG_1RF0LC_1RG1RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_20 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0LE1LA_1RF1RF_0RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_21 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0RE1LA_1RF1RC_---0RB_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_22 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LE_1LE0RF_0RD0LA_0LB1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_23 : ~halts (TM_from_str "1RB1RD_0RC0RD_0LD---_1LE0LG_0RA1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1LB---_1LF1LF_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_25 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_1RE0RE_0LG1RF_1LB0RE_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_828_26 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE0RA_0RC1LF_1RA0LE_1LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

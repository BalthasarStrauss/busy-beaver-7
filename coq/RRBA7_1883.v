(* RRBA7_1883.v — 30 machine-checked BB(7) RRBA proofs (shard 1883) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1883_00 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RG_1LE1LA_0LD1RF_1LD0RF_1LG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_01 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LE0LD_0LC---_1LF0LB_1LG1RB_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_02 : ~halts (TM_from_str "1RB0LE_0LC0LB_1LD0RD_1RE0RA_1LB0RF_0RD1RG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_03 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RB_1LB0LD_---1RF_1RC1RG_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_04 : ~halts (TM_from_str "1RB0LG_0LC0RD_0RC1LA_1RE0RE_1LF1LC_0LB0LF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_05 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LB_0RA1LG_1LF0RG_1RE1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_06 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LA1RD_0RA1RC_1RA0LF_0RE1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_07 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD1RC_1RC1LE_0LG1LA_0LB1LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_08 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_0LE---_1LF1LB_0RA0RG_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_09 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_---1LE_0LA0LB_1RA1LF_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LA0LD_1LE0LA_1RF0LC_1RB1RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LA1LD_1LE0LC_1LC0RG_---0RG_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_12 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD1LF_1RE0LE_0RE1LA_---0LG_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1RD_---0RB_1RB1LF_1LG0LE_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RC1LD_1LA---_0RB1RB_0LG1RB_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_15 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LE1RD_0LA0RB_0LF1LD_0LG---_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE0LF_1RB1LF_0LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_17 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0RG_1LE0LA_1LF0RC_0RB1RA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_18 : ~halts (TM_from_str "1RB1RD_1LC0LF_---0LD_1RE1LB_1RA1LB_0RG1RF_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_19 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RF0LD_1RE1LC_1RB1LE_1LE1RC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_20 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LE1LA_1RF0RB_0LC1LG_1LB1LA_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_21 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LG1LD_1RE0LC_1RF1LF_---1LB_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_22 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0RD_1RG1LE_0LF1RF_1RA0LC_0RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_23 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RD1LD_1LA1LG_0RA0RF_1LF1RE_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_24 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RG1LD_1LE1LA_0LF0RB_0RC---_1RE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_25 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD0RD_0LA0RF_0LB0RG_1RD---_0RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_26 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD0RD_0LA0RF_0LB0RG_1RD---_0RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_27 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RD_1LE0RD_0RB1LA_1LD0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_28 : ~halts (TM_from_str "1RB0LG_1RC1LC_0LD0RF_---0RE_1LA0RA_1LB1RE_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1883_29 : ~halts (TM_from_str "1RB0RA_0LB1RC_1LD0RA_1LE0LD_1LF1LG_1RC1LA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

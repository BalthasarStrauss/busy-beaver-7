(* RRBA7_1135.v — 30 machine-checked BB(7) RRBA proofs (shard 1135) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1135_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD1RB_0RD0LE_0RA1LF_1RC0LA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LA1LD_0RB1LA_1LG0LF_---1LD_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_02 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RB_0RE1LD_0LF1LG_1LA---_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA1LG_1RD0LF_0LC0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RE1LE_1RA0LG_0LD0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_05 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD---_0RE1LA_0RF1RE_1LA1RA_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF0LD_1RE0RA_1RE1LC_0LC1LA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_07 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RB1LB_0LG1LF_0LA1LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_08 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0LA---_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_09 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LC_1LE0LG_0RF1LA_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_10 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LF0LD_0LE1LF_0RB---_1RA0LG_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_11 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LA0LD_1RE---_1LB0RG_0LB0RE_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1LD_0RA1LF_1RA1RE_1RE0LG_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_13 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD0RD_0RE1LA_1LA1RE_0LG1LD_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RD_0LA0RD_1LF1LC_1LG0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_15 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0RD_1RF1LB_0LA0LC_---1RG_0RC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_16 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD1RA_1RE0RB_0LA0LF_0RC0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_17 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RC_1LE0LA_---1LA_0RG0LF_1RG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_18 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LG0LD_0RE1LF_0RA---_1LC0LC_1RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_19 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LD0LC_0RE1LE_1RC1LF_0RG---_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_20 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LD1LB_0RA0LF_0LC1LD_1RA1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_21 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD---_1LE1RA_1LB0RA_0LA1LG_0LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_22 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1RC1RG_0RG0LF_0LC0LD_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_23 : ~halts (TM_from_str "1RB---_0LC1LC_0RG1RD_1LE0RD_1LF1LA_0LE1LB_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_24 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LF1LC_0LF1RC_1LG1LA_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_25 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1LB_0RD1RF_0LF1RG_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_26 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_0LE1LG_1LF---_1LG0LD_0RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_27 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RC_0RB1LG_1LF1RC_1RD---_1LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_28 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RF_0RE0LE_0RA1LB_1RC1RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1135_29 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_1LF1LG_---1RG_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

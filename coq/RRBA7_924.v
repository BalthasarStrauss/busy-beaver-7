(* RRBA7_924.v — 30 machine-checked BB(7) RRBA proofs (shard 924) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_924_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_1LA---_0LF1RA_1LA0LB_0RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_01 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RE_1LE1RE_0RC1RF_0RB1LG_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_02 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LG1RD_0RG0LE_0RA1LF_0LB0RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_03 : ~halts (TM_from_str "1RB1RC_1LC1RF_0RD0LB_---1RE_1LF1LE_0RA1LG_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_04 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LB1RC_1LC1LE_1LG0LA_0LB0RC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB1LD_1LE1RG_1LC0LB_---1RB_1LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_07 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0LF_0RG1LG_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_08 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0LE_1LE1RB_1RC0LA_0RD1LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_09 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LC_0RE1LF_0LE0RA_1RC1LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_10 : ~halts (TM_from_str "1RB1RC_1LC---_1RG0LD_0LE1RF_0RE1RA_1LF0LC_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_11 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD1LD_1RD0RE_1RF0LA_1RA0RG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_12 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RF_1LD1LE_0LG1LB_0RG1RF_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_13 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LD_0RE1LF_1RA0LC_0LD0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_14 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RG_0RE0LE_0RF0LD_1RA1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_15 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_0LF1LE_---0LF_1RB1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_16 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1LE_1LA1LC_1LD0RA_---0RG_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_17 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RF_1LE1LB_0LA0LG_---1RE_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_18 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0RA_1LE1LA_1RG0LF_1LC---_0LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_19 : ~halts (TM_from_str "1RB0RB_0RC1LB_1RD0LE_0LE1RC_0LA1LF_0LG0LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_20 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RC_1LA0RC_1LC1LF_0LB0LG_0RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_21 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RF_1LE1LB_0LA0LG_---1RE_1RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_22 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1LE1RE_0LG1RA_0LG0LF_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_23 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RG_1LE1RE_0LF0RE_1RF0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE1LE_1LC0LC_1LA0RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_25 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_---1RE_0LF0RG_1RA1LG_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_26 : ~halts (TM_from_str "1RB1LC_1LC0RE_---1LD_1RE1LA_1RG0LF_0RE1LF_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_27 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD1LC_1LE0RF_1LB1RD_0LE1RG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_28 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0RD_1LF1LE_1LD1RG_0RB1LA_0LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_924_29 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RC_1LE0RB_1LF1LD_1RE0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_2208.v — 30 machine-checked BB(7) RRBA proofs (shard 2208) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2208_00 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RG0LD_1LE1LF_1RE0RA_0RE0LC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_01 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD1RF_1LB0RA_1LC1LG_---1LD_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_02 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0RD_1LE1RD_1RG1LF_0LA1LB_0RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LF_1RA1LG_1LA---_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_04 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RD_0LE1RG_0RF0LF_1LA0RD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_05 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LA1RC_0LF0RE_0RD0RG_1LB0RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RG1LB_1LF0RD_1RG0LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_07 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LE1RD_1LC0RD_1LB0LA_1RF0RC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_08 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RA_0RC0LE_---0LF_1RA1LB_0RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LA0LD_1LE---_0RB0LG_1LD1RA_1LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_10 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0RC_1LF---_0LC0LE_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_11 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RA_1LB0LD_0RG0LF_0LD1LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_12 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LF_1LE1RD_0RD1LC_0LA1LG_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_13 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_0LA1LB_1LF1LG_0RE---_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_14 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LF_---0RA_0LA1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LF_0RE1LF_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE1LE_0LF0LC_0RB---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LF1LD_0LE0LC_0RA0LG_1RE0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_18 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RF_0LG1LE_0LD0LA_0RG0RC_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_19 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RD0RB_1LF1RB_1RG0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_20 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0LA1RB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RD0LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LB_---1LA_1RF0LF_1LG0RA_1LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_23 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_0RA1LC_1RF1RC_1LE1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_24 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1LE1LF_1RD0LG_1LD0RB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_25 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1RB_0LE1RC_1RC0LF_0RE1LA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_26 : ~halts (TM_from_str "1RB0RB_0LC---_1RE0LD_0RC1LF_1LD0RG_1RG0LD_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_27 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RA0LD_1LE1LG_0LB---_1RC0RA_0RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_28 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1RF_1RE---_1RF0RE_1LB1RB_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2208_29 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LG_1LF0RA_0RF1RE_0RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

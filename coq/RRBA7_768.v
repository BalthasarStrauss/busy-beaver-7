(* RRBA7_768.v — 30 machine-checked BB(7) RRBA proofs (shard 768) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_768_00 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LE1RG_1LD1RB_1LF1LA_1LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_01 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RD_0LA1RE_1LF0RE_1LG0LC_0LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA0RG_0LF0RG_0RC1LE_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_03 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LD0LC_1RE0LF_0RB---_0RB0RE_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_04 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LD1RA_0RE0LE_1RA0LF_0LG0LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_05 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RA1LD_0LE0LG_0LF0LC_1RC1LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA0LB_1LF1RB_0RA0RB_---1LG_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LE0LD_1LB1LG_0RA0LB_1RA0RB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC0RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_09 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RB1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_10 : ~halts (TM_from_str "1RB---_1LC1LF_0LB0LD_1RE0RA_0RF0LA_1RG0LE_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_0LD1LB_1RE0RC_0RA1RF_0RG---_1LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RB1LA_1RF0LC_1RC1LC_1RB1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RF0RG_0RA0RG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_14 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LF0LD_1LE0RA_1RB1LB_0RA1LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_15 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LE_1LE0LA_0RF1RF_1RC1LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_16 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LA0LE_1LF0LD_1LG1RC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_17 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RA0LD_1LA0LG_0LF1LG_---0RA_0LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_18 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LE0LD_0LC0RA_0RF0LG_1LA1RA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_19 : ~halts (TM_from_str "1RB0RA_0RC0RB_0RD1LC_1LD0LE_1RB0LF_1LG1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_20 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0RG---_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_21 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0LB_1LE1RC_0LA1LC_0LG1LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_22 : ~halts (TM_from_str "1RB---_1LC1RB_0RF1LD_1RD1LE_1LB0LC_0RB0RG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_23 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_1LA---_0LF1RA_1LA0LB_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_1LE---_0LB1LB_1RG0RA_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_25 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0LE_0LA1LF_1LG1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_26 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LG_1LE0RD_1LF1LC_0LE0LA_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_27 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD1LC_0RA0RA_0LF1RE_0RB0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_28 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LA_1LE1RF_0LC0LE_0RG1RA_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_768_29 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RC_0RC1LE_1LC1LF_0LG0LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

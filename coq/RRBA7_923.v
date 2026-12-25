(* RRBA7_923.v — 30 machine-checked BB(7) RRBA proofs (shard 923) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_923_00 : ~halts (TM_from_str "1RB---_0LC1LE_0RC1RD_1LB1RE_1LF0RD_1LA0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1LC_0RF0LE_0LD1LD_1RA1RF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_02 : ~halts (TM_from_str "1RB1RA_1LB0LC_1RA1LD_1RE1LC_---0RF_0LA0RG_0RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_03 : ~halts (TM_from_str "1RB---_0LC1RA_1RA1LD_0LB1LE_0RF0LD_1RG0RF_0LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_0LE0RE_1RF0RG_0RG---_0RB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_05 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_1RE1LB_1LF---_1RD0RB_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_06 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0LA_1LE0RC_---1LF_0LB0LC_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RE0RA_0LC0LG_0RB---_1LG1RF_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_08 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LB0RD_1LE1RC_0LF---_0RG0RC_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_09 : ~halts (TM_from_str "1RB---_1LC0LF_1LF0RD_1RB1RE_1LB0LC_1RG0LE_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_0RE0LA_0RA0LC_1RA0RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RF0LD_1LA0LE_1RC1RB_0LG1LF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_12 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RB_0LE0LF_0RA1LD_1LG1LB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RF_1LG0LA_1LA1LC_0RD1RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_14 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD---_1LA1LD_1RD1RG_0LB0LA_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_0RD1RE_1LF1RG_1LB0LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_16 : ~halts (TM_from_str "1RB0RA_1LC0LD_---1LA_1LC1LE_1RF1LB_1RG0RF_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_17 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0RC_0LF0LG_1LC0RF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_18 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RC1LB_1LG1LF_0LA1LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_19 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1LF0LC_1RF1LC_1RF0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_20 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RG_1LF1RE_1LB0RD_1LA0LC_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_21 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RD_1LA0RC_1LF0RB_0RG0LD_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_22 : ~halts (TM_from_str "1RB1LG_1LB0RC_1LE1RD_0RB1RC_1LA1LF_---0LE_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_23 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LD1LC_1LA0LE_0LF0RA_---0LG_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_24 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RD1RC_1LD0RE_0RA1LF_0LB---_0LF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_25 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LD1LA_0LC0LE_1LF0RA_0RA0LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_26 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LG_1LE0RD_1RF0LB_1LE1RD_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_27 : ~halts (TM_from_str "1RB0LB_0LC1LG_---1LD_0LE1LG_1LF0LF_1RG0LG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_28 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_1LF1LC_0RG---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_923_29 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LC1LB_1RA1RF_0LF1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

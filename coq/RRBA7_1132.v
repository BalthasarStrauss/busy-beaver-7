(* RRBA7_1132.v — 30 machine-checked BB(7) RRBA proofs (shard 1132) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1132_00 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_0LD1RC_1LG0LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_01 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_1LE0RF_0RB0LA_0RC0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_02 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RG_1LE---_1LB0LF_1LD1LG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_03 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RG1LD_0RB1LE_1LG0LF_1RC0LD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_04 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD1LB_1LE1LF_1RE1RA_---1LG_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_05 : ~halts (TM_from_str "1RB---_0LC1LG_0RC1RD_1RE0RB_1RF1RA_0RG0LG_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0RE1RG_0RG1RF_1RA0RB_0LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_07 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RD_1LE0RD_1RG0LF_0RE0LE_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_08 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RC_1LE1LA_1LF0LG_1RB---_0RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_0RA1LE_1LF1LD_0LG0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1LD1RF_0RB0LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_11 : ~halts (TM_from_str "1RB0LE_0RC1LE_0LD0RA_1LB0LF_1LC0LA_1LG---_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_12 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0RC_1LF1LA_0RB0LG_0LD0RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_13 : ~halts (TM_from_str "1RB0LF_0LC1LG_---0RD_1RE1LG_1LA1RB_1LD0LG_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_0RF0RA_0RA0LG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_15 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RB_---0LE_1LG1LA_1LE0LD_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_16 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0RC1LE_1LF0LF_0LA1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_17 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD0LF_1RF0LE_0LD0RE_1RA1LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_18 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG1LD_1RE1LD_1LB0RA_1LF0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_19 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0RA_1LE0LF_1RA1LB_1RA1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_20 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1RC_1LE1RA_0LB1LF_1RC0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_21 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD0RA_1LE---_1LF0LE_0LG0LG_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_22 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_0RB0LE_0LF1LB_1LD0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_23 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LE_1RF1LC_0LD0LF_0RA1RF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_24 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1LF_1LE0LA_---1LA_1RG0RG_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_25 : ~halts (TM_from_str "1RB1LC_0RC1LG_1RD---_1LE0RE_1LF1RE_0LB1LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_26 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RE_0LA---_1LF0RG_1LC0LD_0LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_27 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RA_1LE0RB_1RF0LA_---1LB_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_28 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1LE0LG_1LA0RA_0RE1RC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1132_29 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LG_0RA0LF_0LC1LD_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

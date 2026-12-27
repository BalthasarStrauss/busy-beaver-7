(* RRBA7_2388.v — 30 machine-checked BB(7) RRBA proofs (shard 2388) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2388_00 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RA1LD_0LE0LG_0LF0LC_1RC1LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_01 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RG0LC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_02 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RB1LE_1RC1LC_---0LB_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_03 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_1RE0LE_0LA1LF_0LA0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_04 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LC0LD_0LE0LG_1LA---_0RB1RB_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_05 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_1RA1RE_0LF0RC_0RG1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_0RG1LA_1RA1RE_0LF0RC_0LA1LF_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_07 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0RC1RE_0LF1RB_0RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_08 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF1LA_1RA1RE_0LF0RC_---1LG_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_09 : ~halts (TM_from_str "1RB1LC_1LA1RC_0LD0RG_1LE0RE_0RF0LA_---1RA_1RD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LC1RD_0RF0LB_0LA1LD_0RC0RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RF_1LC0RE_---0LD_1RA0RG_0RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0RD_0RF1LB_0LA0LC_---1RG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_13 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE1LF_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_14 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0LA_1LE0RB_1LC0LB_1LG1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_15 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LC0LD_0LF1RA_0RB0LA_---0LC_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_16 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_1RE1LG_1RF---_1LC1RD_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_17 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LD0RC_1LF1LE_---1LC_1LG1LF_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_18 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RA_1LE0LB_1RB0LF_1LD1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_19 : ~halts (TM_from_str "1RB1RE_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_20 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LG1LD_1RD0RA_0LF0RD_1LD1LE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_21 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RC1RD_0RA0RE_1LF1RD_0LG1LE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_22 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LA1LD_1LE0LC_1LC0RF_0RG1RC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_23 : ~halts (TM_from_str "1RB1RF_0LC0LA_1RE1LD_0LB1LD_1RA0RG_0RC1RD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_24 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LD1LC_0LE1LE_0RA0LB_0RA1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_25 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LA1LD_0RB1LG_0RF---_1LG1RG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_26 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RG1LD_0LE0LB_1LF0RE_1RA1RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_27 : ~halts (TM_from_str "1RB---_0LC1RD_0RB1LA_1LE0RF_1LC1LD_0LG1LC_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_28 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RB_1RC0LF_0RF1LG_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2388_29 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_0LE1RE_0LF1LF_1LC0RG_1RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_873.v — 30 machine-checked BB(7) RRBA proofs (shard 873) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_873_00 : ~halts (TM_from_str "1RB0LE_1RC1LC_0LD0RG_1LA1RD_1LB0LF_0LD---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE1RF_---0LG_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_02 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1RG_0RB1LE_0RA1LA_1RD0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_03 : ~halts (TM_from_str "1RB0LG_0LC1RF_0RE1LD_1LC0LB_1RF1LA_0RA0RC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0RD_1RB0RC_1LA---_0RB1LA_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_06 : ~halts (TM_from_str "1RB0RA_0LC0RG_0RE1LD_0LC---_1LF0RA_1LA0LE_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_07 : ~halts (TM_from_str "1RB0RA_0LC1RB_0RF0LD_1LE1LG_1LF---_1RA1RF_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_08 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0RF_1RA0LE_1LF1LD_1RC1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_09 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LA_0RA1RE_1RG1RF_1RD1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD1LB_1LE0RE_0RF0RC_---1RG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_11 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG0LF_0RF1LB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_12 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD0RD_1LF1LE_0LC---_1LA1LD_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE1LE_1LF0LC_1LB---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_14 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RF_1LE1LB_0LA0LB_---0RG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_15 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB0RF_0LF0LG_0LA0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_16 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0RC_0RB0LE_1LF---_1LA0LG_0LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_17 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB0LD_1RE0RC_0LG1RF_---0RB_0RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_18 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LG0LC_0LF---_0RF1RG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_19 : ~halts (TM_from_str "1RB1LE_0LC0RA_0LG1LD_1RA1LF_0RD1LE_0LB---_0RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_20 : ~halts (TM_from_str "1RB1LF_1LB0LC_0LD0LA_0LE0LC_1RF0RE_0RG---_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_21 : ~halts (TM_from_str "1RB1LG_0LC0LF_1RG0RD_0RE0LA_1LF1RE_1LD1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_22 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LA_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_23 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD0LF_1LA0RE_1LF1RE_0LB1LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_24 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_0RE0LD_1RE1LF_1RG1LG_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_25 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA1LD_0LB1LB_0RF1RF_0LG1RD_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_26 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RA0LD_0RC1LE_1LF0LG_1LB---_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_27 : ~halts (TM_from_str "1RB1RA_1LC1RG_---1LD_0LE0LF_0RF0LC_0RA0LE_1LD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_28 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE1LD_1LB0LC_1RA1RB_0RG1RC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_873_29 : ~halts (TM_from_str "1RB1RF_0RC---_0LD1RA_1LE0RF_1LG0LA_0RD0LG_1LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

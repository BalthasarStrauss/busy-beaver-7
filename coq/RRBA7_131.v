(* RRBA7_131.v — 30 machine-checked BB(7) RRBA proofs (shard 131) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_131_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0LF1RE_0LC1RB_1LG---_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_01 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LG1RD_1RA1LE_0LA1LA_---1RG_0LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_02 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RF_0LA1LE_0LC0LB_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_03 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_0LF1RE_1LB0RF_0LC1LG_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_0RE---_0RF0RB_1LD1RE_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_05 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LG_0RE1LF_0LD1RE_---0LA_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD1RB_1LE0LG_1LF1LA_0LA0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_07 : ~halts (TM_from_str "1RB1LD_0RC1LC_1RD0LE_1LA1RC_1RF1LC_0RG0RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_08 : ~halts (TM_from_str "1RB1LD_1LC0RC_0LE0RA_0LB---_1LF1RE_1LA0RG_1RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_09 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LF0LC_1RD0RB_1RG0RF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0RB1LE_0LF0LA_1LC1LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_11 : ~halts (TM_from_str "1RB1LD_1RC1LC_1LD0RE_0LB1LB_1RG1RF_0LA0RD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_1RF0LA_1LB0LG_1LF1RC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_13 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RA_0RE0LA_1RB0RG_1RC---_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0RA_1LE0RB_1LA1RC_1RG0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_15 : ~halts (TM_from_str "1RB1LF_0LC0RF_---1RD_1RE1RF_1LF0LA_1RC0LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_16 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RB0RB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_17 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RA_1RE0LA_1LF---_0LD1LG_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_18 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0LF_0RE1RB_1LB0RD_---0LA_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_19 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LC0LD_0LF1RA_0RB0LA_---0LC_1LB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_20 : ~halts (TM_from_str "1RB1RA_0RC1LA_1RD0LF_1LE0LD_0RF1LD_0LG0RB_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_21 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0LA_1LE---_0LC1LF_1LA0LG_0RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_22 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LD1LB_0RA0LF_0LC1LD_1RA1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_23 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RA0LD_1RE0LG_1RF1LF_1RB1RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_24 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF0RD_0LB1LE_0LD1RC_1RE0RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_25 : ~halts (TM_from_str "1RB1RC_1RC1RF_0LD0LE_0LB1LA_0LD0RF_1RG---_1LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_26 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LF_1LE1RE_1RA0LC_0RG1LE_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_27 : ~halts (TM_from_str "1RB1RD_0RC1RG_0LC1LD_1RA0LE_0RF1LD_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_28 : ~halts (TM_from_str "1RB1RD_1LC---_0LD0RA_0LE0LF_0LG0RF_1RE1RC_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_131_29 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0RA_1LE0RA_1RC0LB_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

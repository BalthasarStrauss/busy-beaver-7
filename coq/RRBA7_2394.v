(* RRBA7_2394.v — 30 machine-checked BB(7) RRBA proofs (shard 2394) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2394_00 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RA0LD_0RE1LC_1LF1RG_0RE1LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_01 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_0RE1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LD1RC_1RA0LE_0RF1LD_1LE1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_03 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD---_1RA0LE_1LG1LF_0RB1LA_0RD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_1LG0RA_1RC---_1RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_05 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RA_1LE---_0RB1LF_1RA0LE_0LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_06 : ~halts (TM_from_str "1RB1RG_0LB0LC_1LD0LF_1LE0RA_1LF1LC_1RD---_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_07 : ~halts (TM_from_str "1RB1RG_1LC0LC_---1LD_1LE1LG_1RF0RF_1LD1RA_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_08 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LA1LD_1RE0LC_1RF1LF_---1LG_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_09 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RF0LD_0LE1LF_1RA1RB_0RA0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_10 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RE0LD_1LC1LF_1RF1RB_0RA1LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RD_1LE1RB_0RA0LB_1RB1LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_12 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RA_0LB---_1LF1RE_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_13 : ~halts (TM_from_str "1RB---_0LC1RD_1RE1LA_1LE0RF_1LC1LD_0LG1RD_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_14 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RF_1LE1RD_1RF1LA_1RC0LG_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_15 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0LE_1LE0RG_1LF1LD_1LC1LA_0LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RG0LD_1LE1LG_0RF1LA_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_17 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1LA_1LG0RE_0LC1RD_0RD0LG_1LC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_18 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0LD_0LE0RA_0LF0RE_1LG1RA_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_19 : ~halts (TM_from_str "1RB---_1RC1RA_1LC0RD_0RE1LE_0LF0RB_0LA0LG_1RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_20 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LG_1RE0LF_0LD0RB_1LB1LC_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_21 : ~halts (TM_from_str "1RB0LC_0LA1RD_1RD1LG_1LE0RB_1LF1LD_1LA0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_22 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LG_1RE---_1LB0RF_0LB1RE_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_23 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE---_0RE0RF_1RF1LG_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_24 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LB_1LE0LG_0RB---_0LC1RB_1RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_25 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_26 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA1RA_---1LE_1LF1LA_1RG1RG_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_27 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_---1LB_1RA1RG_1LC1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_28 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_1RE1LA_0LF0RB_1LA0RD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2394_29 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RF_0RE1LA_1RE0RB_1LF1RG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

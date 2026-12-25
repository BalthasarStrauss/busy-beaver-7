(* RRBA7_1693.v — 30 machine-checked BB(7) RRBA proofs (shard 1693) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1693_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LD0LC_0RB0RE_1LG1RF_1RB1RE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_01 : ~halts (TM_from_str "1RB1LG_0RC1LE_0RD1RC_1LA0RE_1LF0LB_1LG0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_1LC0LD_0RA1RF_---0RA_0RE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_03 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RC_0LE0LA_1LB0LF_1LG0RA_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_04 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LB_1RE0RF_1LE0LF_1RE1LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_05 : ~halts (TM_from_str "1RB0LA_0LC0RF_0LG1RD_1LE0RE_---1LA_1RC0RG_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_0RB1LA_1LA---_1LG0LD_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_07 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RA_0RC0LE_1RA0LF_0LG0LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_0LE0LG_0RF1RA_0RB---_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_09 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LE1LD_0RB0LF_0RA0LG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0RC1LG_1LF---_1LA0RA_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_11 : ~halts (TM_from_str "1RB1LB_0RC0RB_1LD0RF_0LE---_1LF1RA_1LA0LG_0LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_1RE0RA_1RE1LC_0LC1LA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LF_1LC1RE_1LD0RE_1LA0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_14 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RA_1LA1LE_0RA0LF_1RD0LG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_15 : ~halts (TM_from_str "1RB1RA_1RC0RB_0LC0LD_1LA1LE_1LF0LG_0RA0LA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_16 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LB_1LE0RA_0RB1LA_1RG0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_17 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RG_1LE0RF_1LF---_0LG0LA_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_18 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RD0LB_0RA0RD_1RD1LF_0LG0RC_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_19 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0RD_1LE1RC_0LF1LC_0RF1RD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_20 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RF_1RF0LE_0RE1LB_1LC1RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_21 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LB1RD_1RE1RC_1RF0LB_0LA0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_22 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RA1LB_1LF0LE_1RG0LB_0RA0LG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_23 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RF1LD_0LE0LB_0RA0LC_0LG1RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_24 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1LD_1LE0LF_1LF1RE_0RG1LC_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_25 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_1RE1LE_1LF1RC_1RD1LG_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_26 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0RD_1LE1RD_0LA1LB_1RG0LE_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_27 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_1RF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_28 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LG_1LF---_0LC0LE_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1693_29 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

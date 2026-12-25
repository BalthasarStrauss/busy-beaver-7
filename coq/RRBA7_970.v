(* RRBA7_970.v — 30 machine-checked BB(7) RRBA proofs (shard 970) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_970_00 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1LD_1RE0RF_1LC0RF_0LC1RA_0LD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_01 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_1RB1RE_0LF1RB_1LD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_02 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LF0LE_1LG0LD_1LG---_1LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_03 : ~halts (TM_from_str "1RB1LC_1LA1LB_1RD0RE_---0RE_1RB1RF_0LG0RD_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_04 : ~halts (TM_from_str "1RB1LG_0LC0RA_1LE0RD_1RC1RG_0RF0LB_---0RA_0LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_05 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RB_0RE0LF_---1RC_1LA1LB_0LF0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_06 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RG_0LE1LB_1LF---_0LA0RD_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_07 : ~halts (TM_from_str "1RB1RC_0LC0RA_0LE0RD_1LE1LF_1LF1LG_1RB1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE1RD_0LE0LF_1LG1RC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_09 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LB0RF_0RG0LE_1LC1LE_---0RA_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_10 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LE1LD_0RA0RB_1RA0LD_1LC1RG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_11 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD1LG_---1LE_1RA0LF_0LE1RE_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_12 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LG_1RE0RA_1LF1RC_1RB0LC_1RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB1LE_0LD0RF_0RA1RC_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_14 : ~halts (TM_from_str "1RB---_1RC---_1LD0RE_1LF1LC_0LF1RC_1LG0LA_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_15 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LE_1LA---_0RF1LA_0RG1RF_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_16 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_0LB1LA_0RF---_1RG0RG_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_17 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RG0LD_1RA1LE_0LG0LF_0RA0LC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_18 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RF_1LA0RG_0LF0RB_0RA0LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_19 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1RA0LE_1LF1LA_1RD1RG_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_20 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE1RD_0RC0RB_0LA0LC_0RA---_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_21 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LD1RE_1LE1LC_0LF1LA_0RA1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_22 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RG_1LE0LG_1RA0LF_0LG0RB_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_23 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LD_0RE1LG_0RA1LF_1LB0LC_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_24 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RA---_0LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_25 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LE_1RF1RC_0RG1RF_0LA1RB_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_26 : ~halts (TM_from_str "1RB1RD_1RC1RC_0RD1RA_1LD0LE_---1LF_0RG0LA_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_27 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_1LE1LE_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_28 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1RE_1LE0RE_0RA1LD_1RG0LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_970_29 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RB_1RF0LE_0RG1LF_0LA0LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

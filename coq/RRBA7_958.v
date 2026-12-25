(* RRBA7_958.v — 30 machine-checked BB(7) RRBA proofs (shard 958) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_958_00 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LF1LA_---1RE_1LC0RE_0LC1LG_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_01 : ~halts (TM_from_str "1RB---_1LC1RB_0RF1LD_1RD1LE_1LB0LC_0RB0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1RE---_0RB0LC_1RG0RC_1LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_03 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_1LG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_04 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB1RE_0LF1LC_1LD0RC_---1LG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_05 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD0LC_0RE1LA_0RF1RE_1RB---_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_06 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1RE1RC_0LF1LG_---1LB_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0LD_0LE0LC_1RC1LE_1RA---_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_08 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1LE_0LG1LC_0RF0LA_0LC0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB0RG_1LE0LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF1LD_1LE1LA_0LB0LC_---0RB_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_11 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_1RA0RF_1RC1RG_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_12 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LC0LD_0LE0LG_0RF0RB_1RA---_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_13 : ~halts (TM_from_str "1RB1RA_1RC0RB_0LC0LD_1LA1LE_1LA0LF_---1LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LD_1LE1LB_1LA0RG_---0RG_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_15 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RA_0RF0LE_0RD0LD_1RA1LB_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_16 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1LD_1LE1RD_1LB1LA_---0RD_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0LB0RE_1LA1RA_0RC1LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_18 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RB0LE_0RD0LD_1RB---_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_19 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_1LF1LB_0LA0LD_0RA0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_20 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RB1RG_0RD0LF_0LA1RC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_21 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LE1LD_1LB0LC_1RF1RA_---1RE_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_22 : ~halts (TM_from_str "1RB1LD_1LC0LA_---0LD_1RE0RG_0RF1LB_1LE1RF_0RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_23 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_0RA---_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_24 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RG1LA_0RB1LE_1LF1LC_0LG---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_25 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1RD_1RA1RC_0RA1LF_---0LB_0LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_26 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD0RB_1LA0LD_1RF1RC_1RG1LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_27 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1RD_1LE0RB_1LA1LD_---0LE_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_28 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0LF_1LD0RG_1LG1LD_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_958_29 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1LD_0RE0RA_0LA1RD_1RA1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

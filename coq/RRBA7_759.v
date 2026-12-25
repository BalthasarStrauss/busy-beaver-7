(* RRBA7_759.v — 30 machine-checked BB(7) RRBA proofs (shard 759) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_759_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RE_---1LE_0RC0RG_1RA1LC_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RG1LB_1LF0RF_1RG0LC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RC_1LE1RD_0LA1LF_1LC1LA_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_03 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LB0LB_0LG1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LF0LD_1LE0LC_1RA0RG_1RD1RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_05 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LG0RA_1LE1RC_1LF---_1LB0RD_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE0LF_1RB1LF_0LC0RG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_07 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RD_1LE1RB_0RF0LB_1RG0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_08 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RD1LC_1LE1RA_0RB1LF_0RB0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_09 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RB_0RE1RE_1RF0LA_1LA1LE_0LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_10 : ~halts (TM_from_str "1RB1RB_1LC1RA_0LE0RD_0LG0RB_1LF---_0RA1LD_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LC1RD_1LE0RG_0RF1LA_1RF0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_12 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LD0LD_1LA1RE_1LB1RF_1LG0RE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_13 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB1LF_0LD---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_14 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RF_0RC1LE_1RA0LD_1RG0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_15 : ~halts (TM_from_str "1RB1RG_1LC---_0RF1LD_1RE0LC_1RA1RD_1RF0RE_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_16 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LC1RD_1LE---_0LF1LA_1RG1RG_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_17 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RB1LA_1LE0RB_1LC1LD_1LG---_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_18 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LE1RD_1LF0RC_1LA---_1LB1LD_1RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_19 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LB_1RG0LE_1LC0RF_1RA1RA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_20 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RA_1LB1RF_---1LF_0RD0RG_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_21 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LC_1LE---_0RB0LG_1LD0RA_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_22 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD0RB_1LE0LC_---0LF_1RA1LA_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_23 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0LF_1LE0LA_---1LA_0RG1RG_1RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_24 : ~halts (TM_from_str "1RB---_1LC0RF_1LA0RD_1LB1LE_1LD0LD_1RE1RG_1LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_25 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF1RD_1LA1RG_0LB1LA_1RB1RC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_26 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0LG_1RE0RB_1LF0RG_0RG1LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_27 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA1LD_1LE1LF_1LC1RF_0LD0LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_28 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA---_1LE1RG_0RD1LF_1RA0LE_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_759_29 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RA_1LE---_0RB1LF_1RA0LE_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_1767.v — 30 machine-checked BB(7) RRBA proofs (shard 1767) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1767_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RG0LC_0LF---_1RG0RG_0RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LC---_0RG0LF_0LE1LA_0RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0LA0RC_0RG1LF_0LD0LF_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_03 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LB1LA_0LE0RE_1RF---_1RA1RG_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_04 : ~halts (TM_from_str "1RB1LG_1LC0LB_0RE0LD_1LA---_1LB0RF_1RE1LF_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LC0LD_1LE1LG_1LA0LC_1RB0RF_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD1LB_0RE1LG_0RA---_1RD0LB_1LF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_07 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RG_1LE0RE_1RF0LG_0LE1LF_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_08 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE0LD_1RD1RB_0LF---_1LF1RA_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_09 : ~halts (TM_from_str "1RB---_0RC1LF_1LB0RD_0RE1RD_1LC0LD_1LE1LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_10 : ~halts (TM_from_str "1RB0LA_0RC0RG_0RD1LF_1LE1RA_0LA---_1LF0LD_0RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_0RE0LA_0RA1LE_1RA0RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LF1RC_1RF1RG_1LA0RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0LG1LE_0LF1LC_0RB---_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_14 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA1RB_1RG1LF_0RG0LA_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_15 : ~halts (TM_from_str "1RB0LF_1LC0LD_---1LD_1RE1LF_0RA0LB_0RG1RG_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_16 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RG_0RE0LE_0RA0LD_1RA1LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_17 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD1LE_1LC1RD_0LC0LF_0LA0RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_18 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LG_1LF---_0LC0LE_0LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_19 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_---0LG_0RD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_20 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_0LG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_21 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LB1LD_1RD1RE_1LB0RE_1RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_22 : ~halts (TM_from_str "1RB0RD_1RC0LE_0RD1LF_1LE1RD_1LC1LB_---1LG_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_23 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD1RE_1LE1LG_0RF1LD_0RB1RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_24 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LG1LE_0LF1LA_1RB0RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_25 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE1RB_0RB0LF_0RE0LE_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_26 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RA0RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_27 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RA1LD_0RE0LG_---1RF_0RC0LB_1LF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_28 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_1RG1RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1767_29 : ~halts (TM_from_str "1RB1RE_0RC0LA_1RD1RF_1LD1RA_0LF---_1RC0LG_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_1772.v — 20 machine-checked BB(7) RRBA proofs (shard 1772) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1772_00 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0RF_0LA1LG_0LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_01 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LD---_1RA0LE_1RE1LF_0RG0LD_1LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_02 : ~halts (TM_from_str "1RB1RD_1LC1LF_---0LD_1RE0LB_0LB1RA_0RG1LD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD---_0RA1LE_1RF0LD_1RA1RE_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_04 : ~halts (TM_from_str "1RB---_0LC1RF_1LC0LD_1LE1LF_1LA1LA_1LG0RB_1LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_05 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LG1RD_1LE0RB_1LF1LD_1RB1LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1RE---_1LF0RB_0LG1LA_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_07 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD0RE_0LE1RG_1LF0LF_1LA0RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_08 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1RB0LE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_09 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LB0RA_1LE0LG_1LF0RA_1LG1LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_10 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1RA_1LD0LE_---1LF_0RB0LA_0RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_11 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RA_1LB1LE_0RA0RB_0RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1LB---_1LF0LB_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_13 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_1LE1LC_1RF0RF_1RG1RE_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB1LD_1LA0LC_1RG0RA_1RA0LA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_15 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RB1RB_1LF0RB_1LC1LE_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_16 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RB1LD_1RE0LC_1RA1RD_1RG0RE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_17 : ~halts (TM_from_str "1RB0RG_1LC---_0RF1LD_1RE0LC_1RF1RD_1RA1RG_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_18 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RC_0RC1LE_0LD0LF_0LA1LG_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1772_19 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD---_1LE0LA_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

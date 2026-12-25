(* RRBA7_800.v — 24 machine-checked BB(7) RRBA proofs (shard 800) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_800_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0LC_0RE0RF_1LC1RD_1LA1RG_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1LF1RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RB0LD_1LE1LF_1LA0RA_---0LG_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_03 : ~halts (TM_from_str "1RB1LC_1LC---_1LG0RD_1LE1RD_0RB1LF_0LA0LE_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_04 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LG_0LE0LC_0RB0LF_1LC0LE_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_05 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0LB_1RE1RD_1LC1LE_0LG0LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LG_0RD1RE_1LF1RC_---1LB_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_07 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RB_1LE0LE_0RC1RF_0LD0LF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_08 : ~halts (TM_from_str "1RB0LG_0RC1LB_0RD1LE_1LC1RD_0LC0LF_0LA0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_09 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RD1LG_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_1LE1LD_0RA0LF_1RA0LG_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_0LB1LG_1RD0RE_0LF1RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_13 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1RD0LA_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LD_1RC1LE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_15 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD0RD_0RE1LA_1LA1RE_1LG1LD_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_16 : ~halts (TM_from_str "1RB1RE_1LC0LD_---1LA_1RF1LE_0RB0LG_1RA0RE_0RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_17 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE1RG_0LA0LE_0RB1LE_0RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_18 : ~halts (TM_from_str "1RB0RE_0LC---_1LG0LD_1RE0LG_1RF1RD_1RA1RC_0RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA0LE_0LC0RF_1RG---_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_20 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RF_1RE0LA_1LC1RD_1RG1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_21 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RE_1RE1LF_1LB1RB_0RA1LB_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_22 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LE0RD_1LE1LA_1LA1LG_1RB1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_800_23 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1LD_1RE1RB_1LF1LD_0RA0LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_583.v — 21 machine-checked BB(7) RRBA proofs (shard 583) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_583_00 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD0RC_0RE1RA_1LE0LF_1LC0LF_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LE1RD_1LA0RC_0LF1LD_0RF1RC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_02 : ~halts (TM_from_str "1RB0RC_1RC1RB_1RD0RF_0LE1LE_1LA1LD_0LD1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_03 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_1LE1LD_1RF0LA_1LF0RG_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_04 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RA_0LE1LD_1LB0LG_---1RA_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_05 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0LE_0LC---_1LF1LE_0RB1LG_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_06 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RF_0LE0LF_0LA1LD_1LA0LE_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_07 : ~halts (TM_from_str "1RB---_1LC1RE_0RB1LD_0RB0LG_0RF1LF_1RA0LF_0LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_08 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LG1LD_1LE1LF_0RD---_0RA1LA_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LG_0LC0LF_0LC0LA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_10 : ~halts (TM_from_str "1RB1LG_0LC1RC_1RA0LD_1RE1LF_0RB1RE_0LA1LC_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_11 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LB_---0RE_0RA1RD_1RE1LG_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_12 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RC0RD_1LB1RD_---1LF_0LA0RE_0RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_13 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LF1LG_---1LC_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB0LA_0LD0RF_1RG1RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_15 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LD_0RE0RF_1RA0LF_0RG0LA_0LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_16 : ~halts (TM_from_str "1RB1RD_1LC0LF_---0LD_1RE1LB_1RA1RE_0RG1RF_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_17 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RF1LD_0LE0RG_1LC1LA_1LE1RF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_18 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RG0RB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_19 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD0LF_0LE1RC_0RE1LC_0LA1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_583_20 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LF_1LA---_1LF0RB_0LG1LE_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

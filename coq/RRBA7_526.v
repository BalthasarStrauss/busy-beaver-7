(* RRBA7_526.v — 17 machine-checked BB(7) RRBA proofs (shard 526) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_526_00 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LC0LA_1LE1RC_0RF1RE_0RC0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA---_0RB1LA_1LG0LE_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RF_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_03 : ~halts (TM_from_str "1RB1RB_0RC1RC_1LD1RC_0LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_04 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD1RC_1LA0RF_1LD0LB_1LF0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_05 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RB_1LE0LD_1LA1LE_1LG0RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_0LF1LG_1LB0LC_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF1LD_0LE1LG_1LA1LG_1RA1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LE0LA_1LF1RE_0LB0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_09 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LB1RC_0LE0LG_---0RF_0RC1LC_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_10 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LF_---1RB_1LF1RC_0LA0RF_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_1LF1RE_0LB---_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_12 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE1LA_0RE1LD_1RF0LD_1RA1RE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_13 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0RB0LG_1LE0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_14 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1LE0LF_1RA0RC_1LA0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_15 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1RE0LF_1RA0RA_1RE0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_526_16 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RG_1LE---_0RB1LF_1RA0LE_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

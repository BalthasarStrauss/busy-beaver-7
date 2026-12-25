(* RRBA7_443.v — 16 machine-checked BB(7) RRBA proofs (shard 443) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_443_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LF0LE_1LB0LD_1RE1RA_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_01 : ~halts (TM_from_str "1RB0LG_1RC0RC_0LD0RF_---1LE_1LB1LA_1RA1RF_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_1LE1RA_0LF0RG_0RD0LD_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_04 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RA1LD_1LA1LF_1LC1RE_1LG0LC_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF0LD_1RE0LB_0LD---_0RA0RF_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_06 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LC_0RE1LF_0LE0RA_1RC0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_07 : ~halts (TM_from_str "1RB1RG_1LC1RG_---0LD_1LE0LE_1LF0LC_1LG1LB_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RB0LD_0RB0LF_1RA0RB_0RG1LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_09 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0LE_1RA0LE_0RA1LF_0RA0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_10 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RG0LD_1LA1LE_1LC0LF_1RG0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_1RE0RE_0LF0RB_1LA0RD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_12 : ~halts (TM_from_str "1RB---_1RC1RF_0LC1RD_1LE0RA_0RG1LF_1RB0LE_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE1LF_1LF---_1LC0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_14 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0RA_0LE---_1LF1RE_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_443_15 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD0LF_1LA0RA_1LC0LD_1LD1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

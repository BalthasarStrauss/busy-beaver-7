(* RRBA7_510.v — 16 machine-checked BB(7) RRBA proofs (shard 510) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_510_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0LG_0LA---_0RF0RB_1LG1RF_0RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1RD_1RC0LE_0RD1LE_1LD1LG_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RA0LD_0LE0LG_1LF---_1RF0RG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE1LG_1LC---_1LA0RF_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE1RE_0LB0LG_0RA---_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_05 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD1LB_1RE0LD_0RF---_1LA0RD_0LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1LD_1RE1LE_1LC0RA_0LE0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE1LD_0RB1LE_1RB0LF_1LA0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_08 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---1LG_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1LC_0LE0RF_1RA1RF_1LG1RE_0RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_10 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1LD_1RE1LE_1LC0RF_1RB0RG_0LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_11 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB0LF_0RG---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_12 : ~halts (TM_from_str "1RB1RE_0RC1LD_1RD0RF_1LA1LB_1RB0LB_---1RG_0RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LG_0LF0LE_1LD1RF_1RA1LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB---_0RE0RF_1LG0RD_1RE0LG_1LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_510_15 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RB0RB_1LF0RB_1LC1LE_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

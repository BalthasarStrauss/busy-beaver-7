(* RRBA7_469.v — 17 machine-checked BB(7) RRBA proofs (shard 469) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_469_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RE_1RB1LF_1LG---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_01 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD0RA_0LA0LC_0LF0RB_1LG---_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_0LE0LC_0RF0RA_0RB---_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_0LF0LD_0RD1LA_1RD0LC_0LG0RE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_04 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD0LF_1LE0LB_0RA0LC_1RA0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_05 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LG1RD_1RE0RD_0LA1LC_1LE---_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_06 : ~halts (TM_from_str "1RB0RF_0RC1RB_0RD0RG_0RE1RA_1LE0LF_1LC0LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_07 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RD1LC_---0RB_1LF1RE_1LA1LG_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_08 : ~halts (TM_from_str "1RB1LC_0RC0RA_1LD1RF_1LE0RB_1LF0LD_1RG0RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_09 : ~halts (TM_from_str "1RB0LF_0RC1LC_1LD1RE_1LD1LE_1LA0RC_0LG---_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_10 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_1RA1RE_0LF1RB_1RC1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_11 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD0RA_1LE0RF_0RC0LB_1RE0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_12 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LC_1LE0LD_0RF1LC_1LG0RE_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_13 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LF1LD_0RB0LA_0LG1LC_0RC---_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1RA1LE_0RB0RG_1RD1LE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_15 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LD1LC_1LA1LE_1LF0RG_1LD1RD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_469_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LF_0LD0LB_0LG---_0LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

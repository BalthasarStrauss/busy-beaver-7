(* RRBA7_2401.v — 12 machine-checked BB(7) RRBA proofs (shard 2401) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2401_00 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LC0LD_1LE1LG_0LF1LA_1RD---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_01 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_02 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0LF_1LD0RB_1LG1LD_1RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_03 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LG_1RE1RB_1LF0LG_0RA0LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD---_1LE0LE_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_05 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RB_1RE1RF_1RF0RA_1LG0RD_0RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_06 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LB0LD_1LE---_1LF1LA_1RF1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_07 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD---_1LE0LA_0RG1LF_1RA0LE_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_08 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RE_0LB---_1LF0LA_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0RA1LE_1RF0LD_1RC1RE_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_10 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RG_1LA1LE_0RB1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2401_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD1LD_1RE1LA_1RB1LA_0RG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_250.v — 12 machine-checked BB(7) RRBA proofs (shard 250) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_250_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1LD_0LE0LC_1RF0LG_1RE0RB_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_01 : ~halts (TM_from_str "1RB---_1LC1RD_1RC1LB_0RG0RE_0RF1RD_1LG1RA_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_02 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RA---_0RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0LD_0RA0RF_1LF1LA_0LC1LG_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_1LG0RA_1RA---_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA0RD_1LG1RE_1LD1RF_0RB1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RA0LE_1RB1LF_1LG---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_07 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RE1LD_1LE1LC_1LF0RA_0RG1RF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_08 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1LB_1LA0LF_---0RF_1RG0LC_1RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_09 : ~halts (TM_from_str "1RB0RC_0RC1LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_10 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RE0LE_0RA1LF_1LA0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_250_11 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RA_1LB1RD_0LG0LF_0LA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

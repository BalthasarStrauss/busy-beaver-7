(* RRBA7_554.v — 17 machine-checked BB(7) RRBA proofs (shard 554) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_554_00 : ~halts (TM_from_str "1RB1RD_0RC1LC_1RD1LG_1LE0RB_---0LF_0LB0LA_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_01 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0LF_0LE0RA_1RF0LG_1LE0RB_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_02 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_1LB1RD_0LA1LF_0LG0LB_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_03 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LE1LD_1LB0LD_1LA---_0RB1RG_0RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_04 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA0LF_0RB0LG_0RB1LD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_05 : ~halts (TM_from_str "1RB0LC_0RC1RA_0RD1LC_1LD1LE_0RB0LF_1LA0LG_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_06 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RA_1RE1LB_0LB0LF_---1LE_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_1RE1LG_0LD1RF_1LB0RE_1LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_08 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RD0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_09 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD0RD_1LA1RD_0LF1LG_1RG---_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_10 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_1RA0RF_0RG1RG_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA---_1LE1RE_0RA1LF_1RG0LE_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LD_1RB1LB_1RA0RF_0LB0LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RF_0RE1LA_1RE0RB_1LG---_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_14 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_0LD1RE_1LF1RA_0RE1LG_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_15 : ~halts (TM_from_str "1RB---_1LC1RA_1RG0LD_0RE1LF_0RB1RC_0LC0RG_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_554_16 : ~halts (TM_from_str "1RB1RA_1RC1RF_1RD1RD_1LE---_0RG1LF_1RA0LE_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

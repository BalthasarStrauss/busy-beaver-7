(* RRBA7_620.v — 12 machine-checked BB(7) RRBA proofs (shard 620) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_620_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LE0LD_1LE0LC_0RB0RF_1LG1RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0LE---_0RE1RF_1LG1RB_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LF0RD_1LA---_0RB1RA_1LE1LD_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LC_1LA0LF_1LF0RA_0RE---_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_04 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0RB1LE_1RC1LF_1LA0LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_05 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE0LA_0LA1LC_0RD0RG_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC0RG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_07 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LF1RA_0LE1LB_0LC1LD_0RA1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_08 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RC1LD_1LB1LE_0LD1LF_1RA0RF_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_09 : ~halts (TM_from_str "1RB0LC_0LC0RD_---1RD_1LE0RD_1LF1LA_0LE1LG_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RE1RC_0LA1RG_0RA1RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_620_11 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD0RA_1LE---_1LF0LE_0LG0LA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

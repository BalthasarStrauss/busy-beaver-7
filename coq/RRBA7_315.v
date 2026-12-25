(* RRBA7_315.v — 13 machine-checked BB(7) RRBA proofs (shard 315) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_315_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE1RD_1LB0RD_0LB1LF_1LA0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_01 : ~halts (TM_from_str "1RB---_1LC0RB_1RF0LD_1RE1LE_1LB0LG_0LF1RB_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_02 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1LA_1LE0RC_1LF0LG_1LC0RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_03 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RE_0LG1LC_0LA0RC_1LD0LA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0LG_---1LB_1LF0LD_1RA0RF_0RG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_05 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LC0LD_1LE0LD_0RF0RA_0RC1RF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_06 : ~halts (TM_from_str "1RB---_0RC0LA_1LC0LD_1RE0LF_0RB0RA_0RD0LG_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_07 : ~halts (TM_from_str "1RB1LD_0RC1LF_1RD0RF_1RE0LA_1LB1RD_1RG1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_08 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE1LD_0RA0LF_1LF1RA_0LA0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LF1LA_0LC1RE_0RF0RB_0LA1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_10 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RE_1RF0LE_1LF0LC_1LC0RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_11 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LF1LD_1RB0RE_0LC1RA_0LD1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_315_12 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RE1LD_1RA0LC_1RF1LB_0RG0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

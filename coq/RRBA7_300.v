(* RRBA7_300.v — 17 machine-checked BB(7) RRBA proofs (shard 300) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_300_00 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LE1LD_1LC0LC_1LF1LG_1RF0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_01 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD1LE_1LC1RD_0LC0LF_0LA0RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1LF_1RE---_0LF0RB_0RB1LG_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_03 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_1LF1LG_---0RG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_04 : ~halts (TM_from_str "1RB1RE_1LC---_0LE1RD_1LG0RC_0LF1RA_1LD1LF_0LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LD_1LE1LF_1LA0RA_---0LG_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_06 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1LA_0RB0LE_0LC0LF_0LG0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_07 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD0LF_1LE---_1LA0LF_1RB1LE_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_08 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RB_1LB0LE_0LF0RA_0LA0LG_1RD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_09 : ~halts (TM_from_str "1RB1RD_0RC1RD_0LD1RG_1LE---_1LF0LE_0RC0LA_0RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_10 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0LF_1LE0RF_1LA1LB_0LG0RE_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_0RE1RD_1RF0RA_1RB1RG_0LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_12 : ~halts (TM_from_str "1RB0LG_0LC1LD_0RC1RD_1LE1RF_1LE1LF_1LA0RD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_13 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LC_0RE0RA_1LE0LC_0LG1RF_0RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_14 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1LF_1LE0RA_1RE0LC_0RB1RF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_15 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RF_0RC1LE_1RA0LD_1RG0RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_300_16 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RA_1LE---_0RB1LF_1RA0LE_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_623.v — 13 machine-checked BB(7) RRBA proofs (shard 623) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_623_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LD0LC_1RE1LF_0RB---_0RG0LG_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC1LG_1LF0LC_1RA1LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_02 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1LD_0RE1LF_1LB0RF_0LG1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LF_1RA1LG_1LC---_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0RD_0LG0RB_0RA1LD_1RD---_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LB_1RE0LE_0RF1LG_0LA0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_06 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LC1RD_0RB1LE_0LA0LF_1LA---_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0RD_---1RC_1LA1RA_1LE0LG_1LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_08 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1RG_---0RE_0RB1LF_1LA0LE_1RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_09 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD1RG_1RA0LE_0RA1LF_1LA0LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_10 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD---_1LE1LD_0LA0RF_1LG1RA_0RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_11 : ~halts (TM_from_str "1RB0LC_1LA1LD_0RD---_1LE1RG_1LF0RG_0LB1LB_0LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_623_12 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RE1LD_1RA0LC_1RE0RA_1LC1RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

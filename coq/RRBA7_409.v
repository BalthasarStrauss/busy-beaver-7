(* RRBA7_409.v — 14 machine-checked BB(7) RRBA proofs (shard 409) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_409_00 : ~halts (TM_from_str "1RB1LF_1LC0LD_0LE0LD_0LC0LA_1RF0RE_0RG---_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_01 : ~halts (TM_from_str "1RB1LE_1LC---_1LA1LD_1RE0LG_0RD0RF_1LG1RF_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_02 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RF_0RF1LE_1RB0LD_1LD1RG_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LA0LG_1RB0LD_1LC1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_04 : ~halts (TM_from_str "1RB1LD_0LC1LE_0RC1RD_1LB1RE_1LF0RD_1RA0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_05 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LD0LB_0LG0RD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_06 : ~halts (TM_from_str "1RB0RB_0RC1RC_1LD1RE_1LE1LC_0LF1LA_0RA1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_07 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RB_1LE0LF_0LA0LC_1RA1LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LC0RA_1LF1LC_0RE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RC0LG_0LF1RB_1LF0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RA_1LD0LE_0RB1LF_1RA0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_11 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RF_0LB0LE_1RC1LB_1RA0RG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0LE1LA_1RF0LF_0RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_409_13 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RA_1LB1LE_0RA0RB_0RG---_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_3327.v — 11 machine-checked BB(7) RRBA proofs (shard 3327) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3327_00 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0RG1LE_1RF0LD_1RA1RE_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD1RA_1LE1LF_1RC0LD_0RA0RE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_02 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RF0LD_1LE---_1LF1LA_1LB1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_03 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE0RF_1RA0LC_0LF1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_04 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LC0LD_1LE1LF_0RE1LA_1LD0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_0LE---_1LF0RA_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_06 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA---_1LE0LE_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RD_1LE0LE_0RF1LA_1RG1LB_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE---_0LC0RB_1LG0LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_09 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RG_1RD0LE_0LB0LF_1RA1RC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3327_10 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD---_1LE1RA_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

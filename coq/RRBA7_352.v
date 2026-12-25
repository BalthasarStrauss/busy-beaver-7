(* RRBA7_352.v — 10 machine-checked BB(7) RRBA proofs (shard 352) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_352_00 : ~halts (TM_from_str "1RB1RE_1RC1RC_0RD1RA_1LE1RA_1LE0LF_---1LG_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD1RB_1LC1LE_0RF0LA_---1LB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_02 : ~halts (TM_from_str "1RB0RC_1RC---_0RD---_1LE0LG_0RF1LF_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE1LD_0LB1LG_1RG0RF_1RB---_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_04 : ~halts (TM_from_str "1RB1LE_0RC1LE_0LD0RD_1LB1RD_1LF1LG_0RD---_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_05 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0RD_1RE0RC_1LF1RD_1LD0LA_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD1LD_1RA1LE_1RB0LB_0RG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RE1LG_0LF1RB_1LF0LC_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_08 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1RA_1LA0LE_0RG1LB_0RA0LE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_352_09 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LE0LD_1LB1LG_1RF---_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_527.v — 11 machine-checked BB(7) RRBA proofs (shard 527) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_527_00 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RD1LE_1LF0LC_1LC0LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_01 : ~halts (TM_from_str "1RB1LA_0LC0RE_1RF0LD_1RE1LC_1RB1RG_1LA1RC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_02 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_0RC1LE_0LG0LF_1LA0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_03 : ~halts (TM_from_str "1RB0RC_0RC---_0RD0LG_1LE1RD_1LC1LF_0LA0LE_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_04 : ~halts (TM_from_str "1RB0RF_0LC---_1RE0LD_0RE1LC_1RA1RC_1LG1RF_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_05 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LG0LD_0RE1LF_0RA1RE_1LA0LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_06 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LE_1LC0RF_1LF1LC_1RG0RA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_07 : ~halts (TM_from_str "1RB1RC_1LC---_1RA0LD_0RC1LE_1LB0LF_0LG0RE_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_08 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD1RF_0LE0LB_1LA0LC_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_09 : ~halts (TM_from_str "1RB0LG_1RC0RC_0LD1RG_1RF1LE_1LA0LD_1RB0LC_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_527_10 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1RA_1LE1RF_1RC0LB_0RD0RG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

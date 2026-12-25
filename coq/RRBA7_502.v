(* RRBA7_502.v — 11 machine-checked BB(7) RRBA proofs (shard 502) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_502_00 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RB_0RB0LE_1LA0LF_1RC1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_01 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LE0RA_1LB0LC_1RF0LD_1RA1RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_02 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LA0LD_1LE---_0LC1LD_1RB1RG_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_1LF1LC_0LB---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_04 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RA_1RE0LG_1LE0LF_1RA0LG_1LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_05 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD---_1RE1RC_1LF1RD_0RF0LG_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA1LD_0LC1LG_0RF1LE_1RA0LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_07 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD---_0RE1LA_0RF1RE_1LA1RA_1RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_08 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_0RD1LE_1LB0LC_0LG1RF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_09 : ~halts (TM_from_str "1RB1RE_0RC1RF_0LD1RG_0LD1LE_1RA1LB_1LD0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_502_10 : ~halts (TM_from_str "1RB1RF_1RC1RD_0LB---_1LE1RA_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_268.v — 11 machine-checked BB(7) RRBA proofs (shard 268) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_268_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RC_0RE1LB_0LG1LF_0LA0LC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_1LA0LB_0RF1RF_0RA0LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_02 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0LB_1LE0RD_1LF1LC_0LE1LG_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD1LC_1LE1LF_1LA---_0RB0RG_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_0LE1RA_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_05 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RF0LD_1LE1LD_1LB0RG_---0LE_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LC0LD_0LE1LD_0LF1LF_0RG1LG_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA1LD_0RE0RA_0RB1RF_0RC---_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_08 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RA1RD_1RE1LF_1LA1RF_0RE0RG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_09 : ~halts (TM_from_str "1RB1RD_0LC1RG_0LE1LD_1RA0LC_1RF0RC_0RE0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_268_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RE1RD_0RF1LE_1RA0LB_1RG---_0RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

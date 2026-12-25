(* RRBA7_298.v — 10 machine-checked BB(7) RRBA proofs (shard 298) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_298_00 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RE_1RC1LB_1RC1RA_1RG0LC_0RF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_01 : ~halts (TM_from_str "1RB---_0LC0RF_1RG1LD_0LE0LC_0RA0LG_1RC1RB_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_02 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD1RC_0RB1LE_0LA0LD_0RB0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_03 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LA0LD_0RA1LE_---0LF_1RA1LA_0RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_04 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RF1LD_0RE1LE_1RA0LF_1RC0LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_05 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE---_0RE0RF_1LG1LB_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_06 : ~halts (TM_from_str "1RB0LD_1RC---_0LA1RA_0RG1LE_1RC0LF_0LC1LD_0RC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RB_0LG1RE_0LC0RF_1RD1RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LD_0RE1LF_1LB0RF_0LG1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_298_09 : ~halts (TM_from_str "1RB1RD_0LC1RF_0LG1LD_1RE1LF_1LA1LE_1LD0RB_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

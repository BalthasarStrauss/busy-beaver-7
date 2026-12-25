(* RRBA7_362.v — 10 machine-checked BB(7) RRBA proofs (shard 362) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_362_00 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0RE_1RE1RA_1LF1RC_1LB0LF_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_01 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1LD_0LE1LG_1LF0LB_1RG0LG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_02 : ~halts (TM_from_str "1RB0RE_0LC1LF_---1LD_0RE0LG_1RA0LF_0LD0RF_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LG1LD_0LE1LA_1RF0RF_0RE1LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_04 : ~halts (TM_from_str "1RB0LC_1LC1RG_---1LD_0RE1LG_0RF0LD_1RA1RF_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_05 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LC0LD_1LE1LF_1RB0RA_1RE1LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_06 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RD1RB_1RE1RA_1LF1RC_0RE1LA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_08 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_0RF1RE_1LB0RD_1LG0RG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_362_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RF_0LA0LF_1LA---_1LG0RA_0LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

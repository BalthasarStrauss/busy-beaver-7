(* RRBA7_614.v — 13 machine-checked BB(7) RRBA proofs (shard 614) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_614_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD1RE_1LE---_1LA1RA_0RF0LG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LF0LE_1LB0LD_1RE1RA_0RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_02 : ~halts (TM_from_str "1RB1LB_1LC---_0RE1LD_0RA0LC_0RE1RF_1RD1RG_1RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_03 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD---_1LA0RG_1LF0LF_0RC1LA_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB1LD_0LA1RF_1RB0RG_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_05 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LB1LD_1LE---_0RB1LG_1LC0RB_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_---0RA_1LE1LG_1RF1RE_1LD0LE_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0LG_0LG0LE_0RE1LA_0RG---_0LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1LB_0RA0LF_0LC0LD_1RA1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_09 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RE_0RA1LC_0LF1RC_1LG0RD_1LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_10 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0LB_0LG0LE_1LC0RF_1LG1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_11 : ~halts (TM_from_str "1RB0LC_1RC1RD_0RD1LF_1LE1RA_1LA0LC_0RG0RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_614_12 : ~halts (TM_from_str "1RB0LD_1RC1RC_1RD1RA_1LE0RF_0RG0LA_0LD---_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

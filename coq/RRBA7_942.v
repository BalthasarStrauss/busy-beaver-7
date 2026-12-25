(* RRBA7_942.v — 12 machine-checked BB(7) RRBA proofs (shard 942) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_942_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_1LA1RA_1LD1LF_0RG0LB_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_0LA0RB_0RC1LA_1LG---_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_02 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD---_1RA0LE_0RF1LD_1RF0RA_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RA1RE_0RF0LG_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD---_0RE0LB_1LF1RG_1LA1RA_0RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_05 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF0RD_1RA1LE_1LD---_1LG0LA_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_06 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RB_0RF0LA_0LF0LG_1RG---_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_07 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0LE_1LC1LA_1LF1LC_1RA0RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RE0LD_0LC0LG_1RA1RE_0RA---_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1RA_1LB1LE_0RF0RB_0RD1RF_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_10 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA1LE_1LD1LC_1RF0LB_0RE0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_942_11 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RA_0LB---_1LF0LA_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

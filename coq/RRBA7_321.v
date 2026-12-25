(* RRBA7_321.v — 12 machine-checked BB(7) RRBA proofs (shard 321) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_321_00 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LE_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1LE_1RF0LG_---1RG_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_02 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RB1LD_1LA1LE_0RA0LF_1LG0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RB1RA_0LG0RE_0LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_04 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1LG_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_05 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RG_1LB1RB_0LA1RF_0LB0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_06 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RE_1LE1RC_1LA1RA_---1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_07 : ~halts (TM_from_str "1RB---_1LC1LF_1LG1LD_1RE0LC_1RC1RF_1LB0RE_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_08 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LF_1RE---_0RA1RB_0RD1LG_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_09 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LB---_1LE1RA_0RD1LF_1RG0LE_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_10 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1RB0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_321_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RF1LD_1RE0LC_1RF1RD_1RA1RB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_621.v — 12 machine-checked BB(7) RRBA proofs (shard 621) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_621_00 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LA_1LB0RE_1RA0LG_1RD0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_01 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RE0LE_0RA1LF_0RD0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_02 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LD0LC_1RD0RB_1RF0RA_1RG1LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_03 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA0LD_0RD1LE_1LB0LC_1RB1RF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_04 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LD1LE_1RC---_0RA1LF_1RA0LC_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_05 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD1RA_1RE---_0LA1RF_0LG0RE_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_06 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RA1RD_0RG0LE_1LB1LE_---0RC_0LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RD0LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RE0LE_0LA1LF_0LG1LB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_09 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RE0LE_0RB0LD_1RB---_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_10 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0RA_1RA0LE_1LB1LD_1LE0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_621_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RG_1LE0LA_0RB1LF_1RA0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

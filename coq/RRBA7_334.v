(* RRBA7_334.v — 11 machine-checked BB(7) RRBA proofs (shard 334) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_334_00 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE1LB_1LG1LF_0LA---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LD1RE_1RF1LC_0RB1RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_02 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RG_1LE1RC_0LA0RG_0LE0RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD1LA_1LE1RD_0RF1LC_1RF0RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_04 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0RE_1LE1RG_1LA1LB_1LD0LG_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_05 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RF1LD_1LE1LG_1RF1LB_0RA1RB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_07 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1LD_1LC0RF_1RC1LA_0LG1RD_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_08 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_1LE1LF_---0LA_0LA0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_09 : ~halts (TM_from_str "1RB0RF_1LC---_1RF0LD_0RE1LC_1RA1LG_1RG1RC_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_334_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1RG_1LA1RA_1RE1LF_0RC1LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

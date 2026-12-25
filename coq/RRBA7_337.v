(* RRBA7_337.v — 10 machine-checked BB(7) RRBA proofs (shard 337) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_337_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA1RF_1RA1LG_1LE0RC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_01 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE1RD_1LB0RB_0LG1RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_02 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD0RD_0LA0RF_0LB0RG_1RD0RC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC0LE_1RF0RG_1RD---_1RB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_04 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD---_0LE1RG_---1LF_0LG1LB_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_05 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RC_1LE0RB_1LF0LA_0RE1LE_0LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LE_1LF0LC_1LA0RG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_07 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0LF_0LE0LC_1RA1LC_0LD0LB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_08 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RF1LD_1LE1LG_0LC0RA_1RE---_0RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_337_09 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RG1RD_1LE0RF_0RC1LF_1RA0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

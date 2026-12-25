(* RRBA7_348.v — 10 machine-checked BB(7) RRBA proofs (shard 348) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_348_00 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1RA_1LE0LD_0RF0LF_1LB0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA0LG_1LE0LA_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_02 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LC1RA_1LE0LA_0RG0LF_---0LA_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LC_1LE0LD_0RF1LC_1RG0RE_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_04 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RE1LD_1LE1LC_1LF0RA_1RG1RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_05 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LA0RA_0LE0RF_0LB1RG_1RD1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_06 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RB_1LE0RG_1LF0RC_1LA1LD_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_---1LA_1RE0LG_0RF0RE_1LF1RG_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA1LD_1RD1LE_---0LC_0RG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_348_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LE_1LE1RC_0RA0LF_1RC1LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

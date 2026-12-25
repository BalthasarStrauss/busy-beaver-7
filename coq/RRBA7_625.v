(* RRBA7_625.v — 11 machine-checked BB(7) RRBA proofs (shard 625) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_625_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_1RB0RA_0LC1RG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LD1LC_0LE1LF_1LA---_1RA0LG_0RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RE1RG_0RF1LB_0RD1LG_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_03 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE---_1LG0RB_1LE1RA_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_04 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD0LE_1LD0LA_1RB0RE_1LG1LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RC_0RC1LE_1LC1LF_1LG0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_06 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LG1LD_1LE1LA_1RB1LD_0RE1RF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RF1LD_1RE0LC_1RG1RD_0LA---_1LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1RG_1RD0LB_0RF1LE_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_0RE0LD_0RB1LA_1RA0LB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_625_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1RA_1LE1LE_0RF0LA_1RA1RE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

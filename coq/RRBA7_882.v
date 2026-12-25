(* RRBA7_882.v — 10 machine-checked BB(7) RRBA proofs (shard 882) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_882_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RA_1LE---_0RB1LF_1RA0LE_1LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_01 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1LE1LF_0RD0RG_1RE0LD_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_02 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0RG_1LE1RA_0RB1LF_1RG0LE_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE0RA_0RC1LF_1RA0LE_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_04 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LA0LG_1LE1RA_1LG0LF_0LC1LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_05 : ~halts (TM_from_str "1RB0RE_0RC1RD_1RD---_1LE0RG_0LA1LF_1RG0LE_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA---_1LF1LE_1RF0LD_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_07 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD---_1LE1RG_0RD1LF_1RA0LE_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_08 : ~halts (TM_from_str "1RB---_1LC0LC_0RF1LD_1RE0LC_1RG1RD_1RF0RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_882_09 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LE1RD_---0RB_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

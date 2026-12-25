(* RRBA7_272.v — 10 machine-checked BB(7) RRBA proofs (shard 272) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_272_00 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LG1LD_1LE---_1LA0RA_1LB0RF_1LG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0LB_1LA1RA_0LG1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_---1LC_1RA0RB_0LG1LB_0LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1LE1LF_0RA1LA_---1LG_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_04 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_0RC1LE_1LG0LF_0RE0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_05 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_0RF0RB_0RB---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_06 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RG_1LA0LE_0LE0LF_1LD0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_07 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA1RC_1LB1RG_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_08 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LF1RD_1RE0LA_1RC0RF_0RB0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_272_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RF_0LA1LA_1RC0LC_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

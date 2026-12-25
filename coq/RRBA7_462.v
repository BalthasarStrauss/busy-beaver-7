(* RRBA7_462.v — 10 machine-checked BB(7) RRBA proofs (shard 462) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_462_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LF1LD_0RB1LG_1LF0RB_---0LA_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_01 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_1LC1LA_1LB0RG_0RB1RG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RC_0LD1LE_0LA1LA_0RB1LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LG_1RG1LE_---1LF_1LG0LD_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_04 : ~halts (TM_from_str "1RB---_0LC1RD_1LD0LC_0RE0RG_0RF1RE_1LF0LC_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_05 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA1LB_0RG1RF_1LD0RE_0LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1RG0LE_1LG1LF_0LA1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_0LF0LC_0LA0RB_0RC0LG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_08 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE1RG_1LB0RB_1LE1RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_462_09 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RB_1RC0LF_0RG1LG_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

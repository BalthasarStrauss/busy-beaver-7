(* RRBA7_630.v — 11 machine-checked BB(7) RRBA proofs (shard 630) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_630_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LG0LD_1RE0LG_1RA0LD_0RC---_0RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_01 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RC_1LF1LE_0RB0LD_0RF1LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_02 : ~halts (TM_from_str "1RB0LD_1LB1RC_1LA0RC_1RE1LE_1LC0LF_1LG0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_03 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0LC_0LE0LD_1RE1LB_1RG1RF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_04 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RG1LD_1LE0LC_1RE1LF_---0LB_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_05 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RD_1LE0RB_---1LF_1LB1LD_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_06 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LB0LF_0LA0LG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_07 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF1LA_1RA1RE_0LF0RC_---1LG_0LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_08 : ~halts (TM_from_str "1RB---_0LC1RF_1LC0LD_1LE1LF_1RD1LG_1LD0RB_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_09 : ~halts (TM_from_str "1RB0RF_0LC1LA_---1LD_0RE0LG_1RA0LF_0LD0RE_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_630_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_1LD1RE_0RF0LD_0RB0RE_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_649.v — 12 machine-checked BB(7) RRBA proofs (shard 649) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_649_00 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD1RB_1RE0LG_1LF1RC_0LB0LD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_0LE---_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_02 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA1LD_1RB0LF_1RD0RB_0LG1LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_03 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LE0LD_0RB0RF_1LA1RF_1RG---_0RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_0RE1LA_0LF0RD_1RA1RB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_05 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG0LD_1LE1RF_0RD1LB_0RA0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_07 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LE0RB_1LF1LD_1RE0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_08 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RF1LD_1RA0RE_0LB1LB_1LC1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_09 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RD1LD_1LB1RA_0RG1LF_0LB0LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1LC_0RE1LA_0LF0RB_1RD---_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_649_11 : ~halts (TM_from_str "1RB0RF_1LC---_0RG0LD_1RE1LA_1RA1RA_0LG0LB_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

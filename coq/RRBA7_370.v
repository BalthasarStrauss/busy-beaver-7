(* RRBA7_370.v — 12 machine-checked BB(7) RRBA proofs (shard 370) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_370_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LC_0LC0LF_0LG0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_01 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RD_1RA0LE_0RG1LB_0RE1LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_02 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF1LB_1RA1RG_1RF0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_03 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_1LE1LF_1LC---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_04 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LF1LD_1LE1LG_1LC---_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_05 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD1RF_0LE0LG_0RE1LF_1RC0LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_06 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LD1LC_1RB1RD_---1RA_0RA0LG_0RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_07 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LB1RC_1RE0LE_0LA1LF_0LG1LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_08 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LC1LA_0RB0LE_1LF---_1LA0LG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LD1LA_1LG1RE_0LF1RB_0LA1LF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_10 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RG_1LF1LE_1RC1LC_0LA0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_370_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA1LD_1RE0LC_1RA1RD_1LC0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

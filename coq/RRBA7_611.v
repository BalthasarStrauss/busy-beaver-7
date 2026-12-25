(* RRBA7_611.v — 11 machine-checked BB(7) RRBA proofs (shard 611) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_611_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LA0LE_1LB1LF_0LD0LG_0RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_01 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LE_1RA1RD_1LG0LF_---1LC_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LG0LD_1LE0RD_1RF0LF_0LB0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_03 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LA1RD_1LC0RE_1RF0LB_1LE0RD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_04 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0RB1LE_0LF0LA_1LG0RB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_05 : ~halts (TM_from_str "1RB0RA_1LC0LB_0RF0LD_1LE---_0RE1LA_1LB0RG_1RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_06 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RF_0LA1LE_0LC1LB_0RG1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LB_1RC0LF_0LC1RB_1RA1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1RG0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LG_1LE1RG_1RD0RF_---1LC_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_611_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RF_0LA---_0RB1LA_1LG1RF_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

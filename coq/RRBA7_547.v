(* RRBA7_547.v — 10 machine-checked BB(7) RRBA proofs (shard 547) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_547_00 : ~halts (TM_from_str "1RB---_1LC1RB_1RA1LD_1LE0LC_1LF0RF_0RG0RB_1RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_01 : ~halts (TM_from_str "1RB0LE_0LC0LG_1RE0LD_1LB1RD_1RE0RF_0RA---_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LB_1LE0LA_1RB0LG_0RB0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD---_0RE1RD_1LF1LC_0LB0LF_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_04 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RC0LE_0LA1LF_0LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_1LA0RE_0LE0LF_1LG1RC_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_06 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LF1LA_0LC1RE_1LE0RB_0LA1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_07 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1RF_1RE---_1RF0RE_1LB1RB_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LC0RD_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_547_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RF_0RE1LA_1RE0RB_1LD1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

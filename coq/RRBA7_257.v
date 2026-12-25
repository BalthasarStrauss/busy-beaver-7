(* RRBA7_257.v — 11 machine-checked BB(7) RRBA proofs (shard 257) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_257_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LF_1LE0LE_1LA1LB_---0RE_0LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_01 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RD_0LB1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_02 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD0RC_1RA1LE_0LF1LB_1RG0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RB_1RE---_1RF1LA_1LG0RC_0RD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LA_1LF1RF_1LG0LC_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_05 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_0LE1RC_0LA1LC_0LG1LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_06 : ~halts (TM_from_str "1RB---_1LB1RC_0RG1LD_0RB1LE_1RF0LC_1RA1RG_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_07 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LF1RD_0RC0RE_0RC0RB_1LB---_0LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1LD_1RE0LC_1RG1RD_0LD1RG_0RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_09 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LG1LA_1RF1LE_1RA---_1LG0RF_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_257_10 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RD1RB_1LE0LG_1LF1LA_0LA0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

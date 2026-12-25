(* RRBA7_269.v — 11 machine-checked BB(7) RRBA proofs (shard 269) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_269_00 : ~halts (TM_from_str "1RB0RC_1LA0RC_0RD1RC_1LE1RD_0LB1LF_1LG0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_01 : ~halts (TM_from_str "1RB---_0LC0RC_0RA0RD_1LE1RD_1LF1LG_0RD---_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_02 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD0LB_1LE0RD_1LF1LC_0LE0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_03 : ~halts (TM_from_str "1RB1LF_0LC1LF_0RE0RD_1LB1RD_1RC0LA_1LG1LE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LA1LD_0RB1LE_1RB0LF_1LA0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_05 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB1LG_1RF0LE_1LF---_0LC0RG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF1LG_1RC0LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF1RD_1LE0RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_08 : ~halts (TM_from_str "1RB0RB_0RC1RC_1LD1LE_0LA0LC_0RF0LF_1LG1RF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_09 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0RA_1LE1LB_0LA---_0LG1RC_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_269_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1RC1LG_0LF1RB_1LA0RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_420.v — 12 machine-checked BB(7) RRBA proofs (shard 420) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_420_00 : ~halts (TM_from_str "1RB0LB_0RC1LB_0RD1RE_1RE---_1LF0RE_1LG1LD_0LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_01 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LC0LD_1RA0LF_0RB1LE_1RA1LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_02 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_03 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LG1LD_1RA0LE_1RG0RF_1LC---_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LC1LD_1LA1RE_0RD0RB_1LG1RA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_05 : ~halts (TM_from_str "1RB1LF_1LC0LD_---1LD_1RE1LE_0RA0LB_0RG1RG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RE_1LA0LG_0RC1LF_0LB0LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_1LA0RB_0RC1LF_0LB0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_08 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LF1LD_0RA0LE_1LD0LD_0RE1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_09 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RF0RB_1RE0RA_1LA1LG_---0LE_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_10 : ~halts (TM_from_str "1RB0LC_0RC0LA_1LD1RE_1RC1LF_1RC1RG_0RC0RA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_420_11 : ~halts (TM_from_str "1RB---_1LC0RE_0LE1LD_1LA0LG_1LG0RF_1LG1RF_0RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

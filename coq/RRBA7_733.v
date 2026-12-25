(* RRBA7_733.v — 5 machine-checked BB(7) RRBA proofs (shard 733) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_733_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_1LE0LD_1LB1LE_0RG1LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_733_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RB---_1LE1RD_1RF1LG_1LB0RF_0LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_733_02 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD1RF_1LE0RG_1RB1LE_1LA0RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_733_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LD_1LF1RF_0RB0RE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_733_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LA1LE_1LF1RC_0RF0LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

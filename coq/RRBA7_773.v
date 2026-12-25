(* RRBA7_773.v — 5 machine-checked BB(7) RRBA proofs (shard 773) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_773_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LG0RE_0LA1LE_1RG1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_773_01 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LC1LD_1LA0LA_0LA1LA_0RG0RF_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_773_02 : ~halts (TM_from_str "1RB0LC_1RC0RB_1RD1LD_1LE1RB_0LG1LF_0LD1RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_773_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RD_1LE1RA_0LA1RF_0RD0LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_773_04 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RB1RD_1LA0RG_0LF1RB_1LA0LF_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

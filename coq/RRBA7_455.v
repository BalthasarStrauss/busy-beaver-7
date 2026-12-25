(* RRBA7_455.v — 5 machine-checked BB(7) RRBA proofs (shard 455) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_455_00 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LA1LG_1LC1RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_455_01 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RB_0LD1LE_0LF0LA_1RF0RG_0RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_455_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LA_1LE---_0LB1RF_1LG1RG_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_455_03 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1LF_1LA1LE_1RF0LG_1RB0LC_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_455_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RA_0LE0LD_1RF0LF_1RF0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

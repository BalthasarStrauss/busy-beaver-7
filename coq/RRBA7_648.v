(* RRBA7_648.v — 5 machine-checked BB(7) RRBA proofs (shard 648) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_648_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_1LF1LE_1LG1LA_1RC1LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_648_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA0LG_1LD0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_648_02 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_1LG---_0LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_648_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RA_1LE---_0LA0LF_0LD0RF_0RC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_648_04 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1LF_1LA1LE_1RF0LG_1RB0LC_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_2423.v — 5 machine-checked BB(7) RRBA proofs (shard 2423) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2423_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA0LA_0LF0LG_0LC1RC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2423_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LG_---1LE_1LF0LE_1LA0LB_1RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2423_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LF_1LA0RF_1RB0RG_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2423_03 : ~halts (TM_from_str "1RB0LB_1LC0LG_0RE0RD_---1LB_1RF1RE_0LD0LA_1LD1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2423_04 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LF_1RE0RF_1LC1RB_0LB1LG_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

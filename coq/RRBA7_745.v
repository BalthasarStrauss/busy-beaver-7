(* RRBA7_745.v — 5 machine-checked BB(7) RRBA proofs (shard 745) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_745_00 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RA_1LE1LD_1RC0LC_0RB0RG_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_745_01 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1RC_1LE0LG_0RA0LF_0LD0LD_1LF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_745_02 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD0RA_1LE---_1LG1RF_1RF0RB_0LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_745_03 : ~halts (TM_from_str "1RB0LE_1RC0LA_0LD0RG_0LB1RE_0RF0LD_1LD1RA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_745_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RG0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

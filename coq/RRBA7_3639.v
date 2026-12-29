(* RRBA7_3639.v — 5 machine-checked BB(7) RRBA proofs (shard 3639) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3639_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE1LG_1LA0RF_1RB1RD_0LC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3639_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LA_1LE---_1LB0LF_1RB0RG_1RF0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3639_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0LA_1LA0RF_1RB0RA_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3639_03 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0RG_1LC---_0LG0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3639_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LA_1LE---_1LF0RF_1RA0LG_0LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

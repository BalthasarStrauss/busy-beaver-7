(* RRBA7_1255.v — 5 machine-checked BB(7) RRBA proofs (shard 1255) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1255_00 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LB_1LE0RC_1LA0LF_0LE---_1RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1255_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD0LE_0RB1RE_1LA0LE_1RG---_0RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1255_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_0LB1RB_1RF0LD_0RG---_1RA1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1255_03 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD1RE_0RG0RC_1RF0RD_1LA0RA_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1255_04 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LC_0RF1RE_1RA0RD_1LG0RB_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

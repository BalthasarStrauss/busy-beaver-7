(* RRBA7_242.v — 5 machine-checked BB(7) RRBA proofs (shard 242) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_242_00 : ~halts (TM_from_str "1RB1LB_1RC1LB_1LD0RA_1LE0LD_1RF1LD_1RG0RF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_242_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD1RF_0RD1LE_0LA0RG_1RG0LB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_242_02 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0LG_1RB1LE_1RG0LF_1LG---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_242_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LB1RD_1RE0RC_1LA0RG_1RB0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_242_04 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LG_0RB1LF_0RD---_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

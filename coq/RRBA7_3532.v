(* RRBA7_3532.v — 5 machine-checked BB(7) RRBA proofs (shard 3532) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3532_00 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RF_0RE1RB_0RF0LG_1LG0RC_1LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3532_01 : ~halts (TM_from_str "1RB0RB_1LC1LF_0RE0LD_0RB1RB_1RE1RA_0LG0LF_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3532_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_1LE0LG_1RF---_1RA0LB_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3532_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD1RA_1RE---_1LF1LE_1LB1RF_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3532_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RC0LB_1RE0LD_0RG0RF_0RB1RB_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_2987.v — 5 machine-checked BB(7) RRBA proofs (shard 2987) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2987_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA1LD_1RD0RE_0LC0RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2987_01 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1LD_1RC0LE_1LF1LB_0RB1RA_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2987_02 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RA1LD_1RE0LE_1LF1RD_1RA0LF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2987_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RG_1RC0LF_1RG0LB_0RD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2987_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_0LE1LF_1RC0LA_0LC1RG_0RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

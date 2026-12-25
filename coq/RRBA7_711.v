(* RRBA7_711.v — 5 machine-checked BB(7) RRBA proofs (shard 711) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_711_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD0RG_1LA---_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_711_01 : ~halts (TM_from_str "1RB1LG_0LC0RB_1LE0RD_1RC1LD_1LA0LF_0RG0LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_711_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE1RF_0LF0LG_1LB0RC_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_711_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1RF0LE_1LC1RG_1LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_711_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0RA1LE_0RA0LC_0LE0LG_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

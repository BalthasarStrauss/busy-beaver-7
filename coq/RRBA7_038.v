(* RRBA7_038.v — 5 machine-checked BB(7) RRBA proofs (shard 38) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_038_00 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RF0LD_1RE---_0LA0RF_0RG0RC_1RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_038_01 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LE0RD_1LF0RB_0LD1LG_0RC1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_038_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LF1LD_1LA0RG_0RF1LE_---1RG_1LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_038_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LE1LC_0RC0RF_1RG---_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_038_04 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RA_1LF0RE_1RG0LD_1LB1RE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_076.v — 5 machine-checked BB(7) RRBA proofs (shard 76) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_076_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LB1RD_1LA1RC_0LF1LB_1RB0RB_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_076_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_0RD0LF_1RE0RG_1LF1LC_1LA1LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_076_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_1LE0LG_1LC1LF_1RB0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_076_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0RF_1LE1RA_1RC1LD_1RG1RB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_076_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RD_1LE1RC_1LG0LF_0RA0LE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

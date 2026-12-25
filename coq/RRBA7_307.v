(* RRBA7_307.v — 5 machine-checked BB(7) RRBA proofs (shard 307) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_307_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA0LF_1LA0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_307_01 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RA_1LE1RF_1LC0LE_1RC0RD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_307_02 : ~halts (TM_from_str "1RB1LA_1LC0RC_1LF1RD_1RA0RE_0RB0LC_1LE1LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_307_03 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LE1LA_1LC---_1RF0LF_0RG0RF_1LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_307_04 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1LG_1LE1LF_0RC1LF_1RG0LB_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

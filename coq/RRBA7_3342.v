(* RRBA7_3342.v — 5 machine-checked BB(7) RRBA proofs (shard 3342) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3342_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1RF_0LE0RA_0RA0LC_0RG---_0LB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3342_01 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LG_0RE0LA_1RF1RE_1RA0RD_1RC1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3342_02 : ~halts (TM_from_str "1RB1LD_1RC0LD_0RD0RE_1LB0LA_0LF0RG_1LB0RD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3342_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LD1RF_1RB1LE_0LE0LA_1LC1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3342_04 : ~halts (TM_from_str "1RB1LF_0LC0RD_---0RD_1RE0LG_1LA0RG_1RD0LB_0LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

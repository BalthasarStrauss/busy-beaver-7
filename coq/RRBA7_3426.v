(* RRBA7_3426.v — 5 machine-checked BB(7) RRBA proofs (shard 3426) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3426_00 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RD_1RE1LB_1LF1LG_---1LD_0LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3426_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RC1LA_1RE1LB_0RB0RF_0RB0RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3426_02 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RC_1LA0LE_1RB0LF_0LC1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3426_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1LF_1LA1LE_1RF0LB_1RB0LC_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3426_04 : ~halts (TM_from_str "1RB0LG_0RC1RG_1RD---_1LE1LD_1RF1LD_1LG0RB_0LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

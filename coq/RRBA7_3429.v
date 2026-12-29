(* RRBA7_3429.v — 5 machine-checked BB(7) RRBA proofs (shard 3429) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3429_00 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD1LA_---1RE_0LF0RE_1LG1LF_1RE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3429_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1LE0RE_0RB1RF_1LB0RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3429_02 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RG---_0RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3429_03 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0RG_1LE---_1RC0LF_0LG0LB_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3429_04 : ~halts (TM_from_str "1RB1RA_0LC1RG_---1RD_1LD1LE_1LF1LB_1RF1LA_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

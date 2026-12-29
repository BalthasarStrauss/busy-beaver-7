(* RRBA7_3478.v — 5 machine-checked BB(7) RRBA proofs (shard 3478) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3478_00 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RG_1LD0RB_1LF0LA_0LB0LE_1RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3478_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_1LA1RB_1LC1RF_1RB1RG_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3478_02 : ~halts (TM_from_str "1RB0LG_0LC---_1LC1LD_1RE0LA_1LC0RF_1RD0RF_0RB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3478_03 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD0LF_1RE0RD_1LC0RD_1LA---_0LC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3478_04 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LC0RD_0RB0LE_1LD---_0LA0RG_1LB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

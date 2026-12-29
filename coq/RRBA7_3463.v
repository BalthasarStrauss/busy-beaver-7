(* RRBA7_3463.v — 5 machine-checked BB(7) RRBA proofs (shard 3463) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3463_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RG0LA_1RF0LB_---0RD_1RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3463_01 : ~halts (TM_from_str "1RB1LC_0RC0RC_0RD0RC_1RE0LF_0RF0RA_0LG---_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3463_02 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0LE_1RE0RA_1LC0LE_0RG---_0RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3463_03 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1LD_0LE0LE_1LF1LB_0RB1RA_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3463_04 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_0RC0LE_0LE1LF_1LB1RB_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

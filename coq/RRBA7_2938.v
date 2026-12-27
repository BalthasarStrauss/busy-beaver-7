(* RRBA7_2938.v — 5 machine-checked BB(7) RRBA proofs (shard 2938) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2938_00 : ~halts (TM_from_str "1RB0LD_1RC0LC_1RD0RG_1LE1RF_0LA0LA_1RD---_0RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2938_01 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RC_1LF0LA_0LC1LG_1RB0LC_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2938_02 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LF_1RE---_1RA1RE_1LG1LB_0RC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2938_03 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA---_1RE0LG_0LD1LF_0RF1RB_1RF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2938_04 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD0RA_0LE0RB_1LF---_0LG0LA_1RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

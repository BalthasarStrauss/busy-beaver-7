(* RRBA7_3444.v — 5 machine-checked BB(7) RRBA proofs (shard 3444) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3444_00 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD0RE_1RE---_1LA0RC_1LG0RG_0LA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3444_01 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD0LA_0LA0RE_0RF0LD_0RG1LA_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3444_02 : ~halts (TM_from_str "1RB1RA_1LC1RF_---1LD_0LE1LB_1RF1RG_0RA1LE_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3444_03 : ~halts (TM_from_str "1RB1LB_0RC1RF_1RD0LE_1RE0RA_1LC0LE_0LA0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3444_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RA_0LE0LG_0RF0LC_1RG1LA_1LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_3528.v — 5 machine-checked BB(7) RRBA proofs (shard 3528) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3528_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB0RD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3528_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0RG_1RA1LE_0RE1LD_0LE1LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3528_02 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RG_0LE---_0RF1RF_0LA0RA_1RE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3528_03 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD0LA_1RE0LF_1RF1RE_1LC0RF_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3528_04 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_0LE1LA_1RE0LB_1RG0LF_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

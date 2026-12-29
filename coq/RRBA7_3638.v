(* RRBA7_3638.v — 5 machine-checked BB(7) RRBA proofs (shard 3638) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3638_00 : ~halts (TM_from_str "1RB0RC_1LA1LG_1RE0LD_1LC0LG_0RD1RF_1RA---_1RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3638_01 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RG1RD_0LE1RD_1LF1LE_0RB0RG_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3638_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LF_1LF1LC_1RB0LG_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3638_03 : ~halts (TM_from_str "1RB1LG_1LC1RG_1LE1LD_1LC0LA_0LF---_1RG0LB_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3638_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LC_0RE---_1LF1RA_0LA0LG_0RE1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

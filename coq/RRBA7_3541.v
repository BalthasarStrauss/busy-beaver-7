(* RRBA7_3541.v — 5 machine-checked BB(7) RRBA proofs (shard 3541) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3541_00 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RE_1LA1RC_0LF0LB_1LD0LG_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3541_01 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RA_1RF1LE_0RE1LD_1RB0LG_0LE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3541_02 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RB_0LF1LE_1LG0LC_0RB0LB_0LF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3541_03 : ~halts (TM_from_str "1RB0LD_0LC0RA_1LE1RD_0RB---_1RB0LF_1LG0RC_0LB1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3541_04 : ~halts (TM_from_str "1RB0RC_0LC0LC_0RF0RD_0LE1RA_1RD1LE_1LB0RG_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

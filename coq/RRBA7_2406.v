(* RRBA7_2406.v — 5 machine-checked BB(7) RRBA proofs (shard 2406) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2406_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LG0LD_1RA1LC_0LF---_0LB1RD_0RF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2406_01 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RF1LD_1RE0LB_1RA0RB_0RE---_0LG1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2406_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0RD0LE_1LF0LG_1RB1LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2406_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1LE_1LE0LD_1RA0LF_1LC0LF_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2406_04 : ~halts (TM_from_str "1RB1RC_1RC1LG_1RD0RA_0LE1LB_1LF1LE_0RG0LD_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

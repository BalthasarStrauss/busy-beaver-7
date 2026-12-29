(* RRBA7_3519.v — 5 machine-checked BB(7) RRBA proofs (shard 3519) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3519_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LC_1LE0RB_0LF1LC_0RA0LE_0RF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3519_01 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RB_0LG1RE_0LE1LF_1LD0LC_0RB0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3519_02 : ~halts (TM_from_str "1RB0LG_1RC1LA_1RD0RA_0LE1LB_1LF1LE_1RB0LD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3519_03 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RA_1LF1LB_1LB0LC_0LG0LB_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3519_04 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RE0RD_1LB1RA_1LF---_1RD0LG_1RF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_3458.v — 5 machine-checked BB(7) RRBA proofs (shard 3458) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3458_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LA_1LA0RG_1RB0RG_1RB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3458_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_0RB1LA_1LA0LG_0LC0LD_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3458_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE1LC_0RF---_1RF0RG_1RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3458_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LC_1LE1LC_0RA---_1RG0RF_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3458_04 : ~halts (TM_from_str "1RB0LG_1LC---_1LE0RD_0RA1RC_1LF1LE_1LG0RC_0LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

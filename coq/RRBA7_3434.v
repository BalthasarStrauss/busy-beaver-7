(* RRBA7_3434.v — 5 machine-checked BB(7) RRBA proofs (shard 3434) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3434_00 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_1RA1LB_0RF0LC_1RG1LC_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3434_01 : ~halts (TM_from_str "1RB0LA_0RC1LC_0LD0RG_1LE---_0LA1LF_0RF1LG_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3434_02 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LE0LD_0RB0LC_1LD1LG_1RA0RF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3434_03 : ~halts (TM_from_str "1RB---_0LC0RD_0LG1LA_1LE1RD_0LF0RC_1RD1LC_1LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3434_04 : ~halts (TM_from_str "1RB---_0LC1LF_1RA0LD_0LE1LA_0RF1LE_1RG1LB_1LD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

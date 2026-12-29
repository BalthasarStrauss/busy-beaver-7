(* RRBA7_3500.v — 5 machine-checked BB(7) RRBA proofs (shard 3500) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3500_00 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LE1RD_0RB1RF_0LA0LF_0RD1LC_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3500_01 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RD0LC_0RE1RA_0LB1RF_0RG---_1LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3500_02 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LF0RD_0LG1LE_1RA---_0RE1LD_1LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3500_03 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LC0LD_1LE1LD_1LF---_1LA0LA_0RB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3500_04 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RE_1LE0RA_---1LF_1LG1RB_0RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

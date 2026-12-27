(* RRBA7_2408.v — 5 machine-checked BB(7) RRBA proofs (shard 2408) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2408_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RF_0LE1LG_0RA0LF_1RC1RB_0LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2408_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0RA_1RE1LF_---0RF_1RG0LA_1RC1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2408_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_1LE1LD_0RA0LF_0LD1LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2408_03 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LD1LC_1LA1LG_1RF1RB_1LD0LB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2408_04 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE1LD_1LE1LG_1RB0LE_0RB0LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

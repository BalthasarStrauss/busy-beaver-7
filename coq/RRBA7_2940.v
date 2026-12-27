(* RRBA7_2940.v — 5 machine-checked BB(7) RRBA proofs (shard 2940) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2940_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD0RG_1RA0LB_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2940_01 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LA_1LE---_1LA0LF_0RF1RG_1RE1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2940_02 : ~halts (TM_from_str "1RB1RA_0LC0RC_0RA1RD_1LE---_0LC0LF_1LE1LG_1RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2940_03 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LA1LD_0LE0RC_1LB0LG_0RD1RC_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2940_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RB1LD_0LE---_1RF1LE_1RA0RC_0RF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

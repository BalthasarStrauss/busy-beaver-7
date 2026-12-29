(* RRBA7_3567.v — 5 machine-checked BB(7) RRBA proofs (shard 3567) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3567_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LE_1RE1RF_1LF---_1LC0RA_0RF1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3567_01 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LA1LD_0RA0LE_1LA0LF_1LG---_0LD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3567_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF0LD_1RE0LB_1RA1LA_0RG0LF_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3567_03 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1LA_0LE1LD_1RF0LE_1RC0LA_0RF1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3567_04 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_---1RE_1LF0RE_1RG1RF_1RA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

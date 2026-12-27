(* RRBA7_2931.v — 5 machine-checked BB(7) RRBA proofs (shard 2931) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2931_00 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1RD_1RE1RA_1RF---_0LG0RB_1LB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2931_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LG0LD_1RE0LE_1LF---_1LC0LE_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2931_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LG0LD_1RE0LE_1LD1LF_---1LC_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2931_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF1LD_0LE---_1RA1LE_1LC0RG_0RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2931_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_1RE1LF_1RA0RE_1RD0RC_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

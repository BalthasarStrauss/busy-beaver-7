(* RRBA7_3492.v — 5 machine-checked BB(7) RRBA proofs (shard 3492) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3492_00 : ~halts (TM_from_str "1RB0RA_0LB0RC_1RD0RG_1LE1RA_0LA0LF_1LE1LD_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3492_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RB1LD_0RD1LC_1RA1LB_0RB0RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3492_02 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD0LB_1RE0LB_1RA0RE_1RD0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3492_03 : ~halts (TM_from_str "1RB1RF_1RC1RD_0LD0LG_1RF1LE_1RA0LC_0RA---_1LG1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3492_04 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RE0LD_1LC1LB_1RF1RE_0RA0RD_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_3499.v — 5 machine-checked BB(7) RRBA proofs (shard 3499) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3499_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB---_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3499_01 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_1LD0LB_0RG0RC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3499_02 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RA1LA_1RE1LF_1RC0RG_---0LG_0RB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3499_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LB_0RF1RB_1LD0RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3499_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_0RD0LF_1RE1LG_1LC0RA_1LC0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

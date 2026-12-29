(* RRBA7_3513.v — 5 machine-checked BB(7) RRBA proofs (shard 3513) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3513_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RG_0LE---_1LF0LE_1LA0LD_0LF1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3513_01 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RE0RD_0LC1LB_1RG0LF_---0LD_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3513_02 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1LG_1LE1LF_0RC1LF_1RG0LE_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3513_03 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RF1LD_1RA1LB_0RA0LC_---1RG_0RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3513_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RD0LB_1RE1RD_0RA0RB_0LC1RG_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

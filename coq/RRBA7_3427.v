(* RRBA7_3427.v — 5 machine-checked BB(7) RRBA proofs (shard 3427) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3427_00 : ~halts (TM_from_str "1RB---_1LC1RC_1LA1RD_0RE0RE_1LF0RG_0LF1LC_0RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3427_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0LA_1LF0RF_1RB0RA_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3427_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_0RE0RF_1LD1RF_0RB1RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3427_03 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RE_1LA1RG_0RF---_1LG0RB_1RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3427_04 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD1RC_1LE1LD_0RB0RF_---1RG_0RF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

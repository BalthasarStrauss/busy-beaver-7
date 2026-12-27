(* RRBA7_2939.v — 5 machine-checked BB(7) RRBA proofs (shard 2939) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2939_00 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_0RF0LC_1LA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2939_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_1LA0RD_0LC1RB_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2939_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LD_1LG0LC_1RF---_0RA0RG_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2939_03 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LE0LD_1LB1LF_1RA1LG_---0RE_1LC1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2939_04 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RC_1LB0RA_1RF1LF_1LG---_1LB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

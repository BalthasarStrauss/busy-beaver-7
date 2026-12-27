(* RRBA7_3352.v — 5 machine-checked BB(7) RRBA proofs (shard 3352) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3352_00 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF1RC_1LA---_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3352_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LD_0RE0RF_1RA1LB_0RB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3352_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RG0LD_0LE---_0LF1RC_0RF1LC_1LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3352_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RA_1LF0LE_1LG0LD_1LA1LG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3352_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RB_0RG0LA_1RF0LB_---0RD_1RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_2965.v — 5 machine-checked BB(7) RRBA proofs (shard 2965) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2965_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1LA_1LE1LF_0RC1LF_1RA0LE_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2965_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RE_0LE1RC_1RA0RF_0LC0RD_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2965_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RF1LD_1RA0LG_0LC1LA_1RB---_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2965_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_1LA0LC_1LD1LF_1RB1RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2965_04 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LC_1LA0RC_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

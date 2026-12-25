(* RRBA7_681.v — 5 machine-checked BB(7) RRBA proofs (shard 681) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_681_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RE0LD_1LC1LD_0RB1LA_1RA1RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_681_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_0LD1RE_1LF---_0RA0RG_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_681_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RC_0LE0LA_1LB1LF_1LG0LD_0LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_681_03 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_0LA0RB_0LG1LF_1LB0LD_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_681_04 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LG1LD_0LE1LD_1RE1RF_0RA0RF_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

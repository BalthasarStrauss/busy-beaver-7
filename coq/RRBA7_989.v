(* RRBA7_989.v — 5 machine-checked BB(7) RRBA proofs (shard 989) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_989_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RD0LC_1RE1RB_1LA0RE_1RD---_0LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_989_01 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1RE0RA_1LB0RF_0RE0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_989_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1RC_0LB0LG_1RB1LA_0LC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_989_03 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD0RA_1LE1RF_0LB0RC_0RB0LG_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_989_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RC_1LE---_0LG1LF_1LG1LD_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

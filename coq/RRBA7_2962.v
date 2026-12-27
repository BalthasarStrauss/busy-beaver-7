(* RRBA7_2962.v — 5 machine-checked BB(7) RRBA proofs (shard 2962) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2962_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0RB_1RG---_1RD0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2962_01 : ~halts (TM_from_str "1RB0LB_1LC0LG_0RD1LC_1RE1RD_0LF0LA_---1LB_1LF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2962_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0LB1LF_1RB0RA_1RG---_1LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2962_03 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LD0LC_1RE1LD_1RG1RF_1LB0RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2962_04 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LG_1RE---_1LE1RF_1RA0RA_1LE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

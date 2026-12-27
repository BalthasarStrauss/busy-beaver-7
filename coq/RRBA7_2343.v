(* RRBA7_2343.v — 5 machine-checked BB(7) RRBA proofs (shard 2343) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2343_00 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE1LD_0LB1RG_1RA0RE_0RD0RC_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2343_01 : ~halts (TM_from_str "1RB1RG_1LC1RG_0RA1LD_1RE---_1RC1LF_0LG0LE_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2343_02 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_0RE1LB_0LB1RF_0LB0RA_0RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2343_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1RA1LF_0LC1LA_1RC1LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2343_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE1RC_0LA---_0LG0RB_1LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

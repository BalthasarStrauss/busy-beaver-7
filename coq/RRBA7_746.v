(* RRBA7_746.v — 5 machine-checked BB(7) RRBA proofs (shard 746) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_746_00 : ~halts (TM_from_str "1RB0RC_0LC1LF_0RE1RD_0LE0RG_1RB0LF_1LB1RC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_746_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LA_1LF0RG_1RE---_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_746_02 : ~halts (TM_from_str "1RB1LF_1LB0RC_0LG1LD_0LE---_1LF1RG_1RB0LC_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_746_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_746_04 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RA1LD_0LC1LD_0RA1RF_0RG1RA_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

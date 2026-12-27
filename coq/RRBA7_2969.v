(* RRBA7_2969.v — 5 machine-checked BB(7) RRBA proofs (shard 2969) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2969_00 : ~halts (TM_from_str "1RB0LC_1RC0LF_0LD1RB_---0RE_1LF0LA_0LG0RB_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2969_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RC_1LA0LE_0LA0LF_0RD1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2969_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RB_0LE1LA_1LF0LD_1RB---_1LB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2969_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1RA1LF_0LC1LA_1LF1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2969_04 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LF_1RE---_1RA1RE_1LG1LB_0RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

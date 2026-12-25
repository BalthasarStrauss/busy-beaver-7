(* RRBA7_425.v — 5 machine-checked BB(7) RRBA proofs (shard 425) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_425_00 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE1RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_425_01 : ~halts (TM_from_str "1RB0RF_1LC1LD_0RA1RD_1RC0LE_1LB0LF_1RG1RC_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_425_02 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1RG_1RF0RB_1RD0RD_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_425_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB1LD_0RE---_1LF0LE_0LB1LG_0LE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_425_04 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD1LF_1RE1RG_0LF0RE_0LA1LA_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

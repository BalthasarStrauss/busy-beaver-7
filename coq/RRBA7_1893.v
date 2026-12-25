(* RRBA7_1893.v — 5 machine-checked BB(7) RRBA proofs (shard 1893) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1893_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB1RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1893_01 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1LA_0RG1LE_1LC0LF_0RC0LA_0RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1893_02 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1RA_1RE---_1LB1RE_1LE1LF_1LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1893_03 : ~halts (TM_from_str "1RB1RC_1LC0RE_---1LD_0LE0LF_1RA1RB_0LG0LF_0RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1893_04 : ~halts (TM_from_str "1RB---_1RC0LA_0RD1LG_1RE0LF_1LF0RE_0LC1LB_0LD1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

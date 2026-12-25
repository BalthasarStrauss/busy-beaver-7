(* RRBA7_1786.v — 5 machine-checked BB(7) RRBA proofs (shard 1786) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1786_00 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LE_1RE0RA_1LC0LE_1RF0RG_0RD1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1786_01 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1LF_1RD0LE_---1LF_0RG0LG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1786_02 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RD_1LE1LA_1LG1LF_0LD---_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1786_03 : ~halts (TM_from_str "1RB0LG_1LC---_0RD1RD_1LE0RC_0LE1RF_0LA1RA_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1786_04 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_1RE0RB_1RA0LF_---1LE_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

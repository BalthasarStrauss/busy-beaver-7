(* RRBA7_014.v — 5 machine-checked BB(7) RRBA proofs (shard 14) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_014_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RF_1LE0LD_1LF1LC_1RB0LC_0RA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_014_01 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_1LE1LC_0RB1LA_0LG1LE_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_014_02 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_0LE0LF_1LC0LF_1RF1RA_0RC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_014_03 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1RA_1LE0RB_0LE0LF_1RG1RD_1RG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_014_04 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RA_1LE1RG_1LF0LE_1RB1LF_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

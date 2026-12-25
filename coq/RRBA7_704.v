(* RRBA7_704.v — 5 machine-checked BB(7) RRBA proofs (shard 704) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_704_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LD0LC_1RE0RG_1RA1RF_1LG---_1LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_704_01 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_1LE0RA_0LF1LC_1RG0LC_0RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_704_02 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD1RD_1RE0RC_1LF1RA_---0LG_1LG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_704_03 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE0LD_1RA0LG_1RF0RD_0LC---_1LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_704_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RB_0LD0LE_1RA1RF_1LE1LD_1RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_3450.v — 5 machine-checked BB(7) RRBA proofs (shard 3450) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3450_00 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LG_0LE0LD_0RF0LG_0RG---_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3450_01 : ~halts (TM_from_str "1RB1RB_1LA1RC_1RD0RA_1LD0RE_---0LF_0LG1LG_1RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3450_02 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0RE_1RE---_1LA0LF_1LE1LG_1LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3450_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD0LC_0RE1RA_1LB1RF_0RE0RF_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3450_04 : ~halts (TM_from_str "1RB0RG_0LC0RF_---1LD_1LE1LD_1RB0LD_1RA1RD_0RB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_730.v — 5 machine-checked BB(7) RRBA proofs (shard 730) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_730_00 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LE0RD_1RC1RB_1LA0LC_1LC1RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_730_01 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1RC_0RF1LE_1LG0LD_1LC1RG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_730_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_0RG---_0RC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_730_03 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1LE_1RC---_0RB1LF_0RB1LG_0LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_730_04 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RA_0LE0LD_1RF0RC_1RE1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

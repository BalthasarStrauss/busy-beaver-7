(* RRBA7_1256.v — 5 machine-checked BB(7) RRBA proofs (shard 1256) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1256_00 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LB_0RF0LE_1LC0RA_1LE1RG_0LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1256_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RD1LD_1RB0LE_0RF0LF_1LG0RC_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1256_02 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RB_0LC0LE_1LA0LE_1RG0RD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1256_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LA0LE_1LF1LD_1LG1LC_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1256_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LC_1RA0LF_0RB1RD_0LD0RE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

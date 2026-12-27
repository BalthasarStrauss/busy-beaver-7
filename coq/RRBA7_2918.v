(* RRBA7_2918.v — 5 machine-checked BB(7) RRBA proofs (shard 2918) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2918_00 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0LC_1RE1LC_0RF0RG_1RB0LC_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2918_01 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RF_1LB1RD_1LC0LB_0LA1RG_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2918_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0LE1LC_1LF0LC_1LG0RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2918_03 : ~halts (TM_from_str "1RB0RC_1LA0RC_1LE0RD_1RC1RA_0LF0LC_1LG1RC_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2918_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF1RD_0RG1LE_1LB0LE_1RF1RB_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

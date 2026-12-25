(* RRBA7_782.v — 5 machine-checked BB(7) RRBA proofs (shard 782) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_782_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LF0LE_0LD1LD_1LA0LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_782_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1RE_0LC---_0RF0RA_0LG0LG_1LA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_782_02 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RF_0LE1RA_1LF0LB_0RA0LD_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_782_03 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0LC_0RE0RB_1RF0RG_1LC1RE_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_782_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1RD_0LA0RE_1RC0LF_1LE0LF_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

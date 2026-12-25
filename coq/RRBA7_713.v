(* RRBA7_713.v — 5 machine-checked BB(7) RRBA proofs (shard 713) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_713_00 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD---_0RE1RF_1LF1RE_0RA0RD_1LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_713_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RD1RD_1LE0RC_0LE0LF_1RA1RC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_713_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LC0LD_1LE1LC_1RB1RA_1RE0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_713_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_0RA1RF_1LE0LG_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_713_04 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LD1LC_0LE1LE_1LA0LF_0RA1LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

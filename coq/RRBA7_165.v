(* RRBA7_165.v — 5 machine-checked BB(7) RRBA proofs (shard 165) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_165_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RD_1LE1RC_1LA0LE_1RE1RG_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_165_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RF_1LA1LE_0LD1RG_0RE0RA_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_165_02 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RF_0LA0RB_0RB0LD_1LA0RD_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_165_03 : ~halts (TM_from_str "1RB1RC_0RC0LB_1RD1RG_1RE0LG_0LF0RC_1LB1LF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_165_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0LF_1RE1LD_0RA0RC_1LC1RC_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

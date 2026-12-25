(* RRBA7_1697.v — 5 machine-checked BB(7) RRBA proofs (shard 1697) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1697_00 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_0LE0LD_1RF0RC_0LF1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1697_01 : ~halts (TM_from_str "1RB0RC_1RC1RB_1RD0RA_1LE0LG_1LF0LE_1RC1LD_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1697_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LD_0RD1RB_0LC1LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1697_03 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RE0LD_1LE0LB_1LC1RF_0RA1RF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1697_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1LG_0LE1LG_1LF---_0LA1LC_0RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

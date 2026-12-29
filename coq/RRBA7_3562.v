(* RRBA7_3562.v — 5 machine-checked BB(7) RRBA proofs (shard 3562) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3562_00 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_1LF0RG_---1RG_0RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3562_01 : ~halts (TM_from_str "1RB0LD_0LC1RB_1LD0RB_1LE1LC_1RF1LG_0RA1RF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3562_02 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1RA_1LF0LE_0RC0LE_1RC0RE_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3562_03 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RF_1LE0LD_1RC0LD_1LA1RG_0RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3562_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RC_0RE0RA_1LA---_1RE1LG_1LB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_2573.v — 5 machine-checked BB(7) RRBA proofs (shard 2573) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2573_00 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE---_0LB1RF_0RG0LA_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2573_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1RE---_0RA1LF_0LG1LA_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2573_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RC1LA_1RE1LB_1LB0RF_0RB1RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2573_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LF_0LG1LF_1RA0LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2573_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RB0LD_1LE1RE_0LC0RE_1RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

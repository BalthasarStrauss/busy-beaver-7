(* RRBA7_691.v — 5 machine-checked BB(7) RRBA proofs (shard 691) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_691_00 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LF_0RE1LD_0RB1RE_1LA1RD_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_691_01 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1RE1LG_1RB0LF_0LC1LE_1LG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_691_02 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD1RF_1LE0LB_1LA0RB_0RE0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_691_03 : ~halts (TM_from_str "1RB---_0LC0LG_1LF0RD_1RE0RA_0RC1RB_1LE0RG_0LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_691_04 : ~halts (TM_from_str "1RB1RA_0LC0LA_1RF1LD_1LE0LF_1LC---_0LF0RG_0RA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

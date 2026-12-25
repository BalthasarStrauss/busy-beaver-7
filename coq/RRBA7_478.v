(* RRBA7_478.v — 5 machine-checked BB(7) RRBA proofs (shard 478) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_478_00 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_1RF0RC_0LF1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_478_01 : ~halts (TM_from_str "1RB0RA_1LC1LB_1RD0LC_1LB1RE_0RG0RF_1LA0RB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_478_02 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RB_0RF1RG_1RB0RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_478_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1LD---_1RG0RD_1LA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_478_04 : ~halts (TM_from_str "1RB0RF_0RC1LG_0RD0LA_1LD1RE_1LF0LE_1RA0LB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

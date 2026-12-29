(* RRBA7_3412.v — 5 machine-checked BB(7) RRBA proofs (shard 3412) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3412_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_0LG1LE_1LC0LF_1RA0LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3412_01 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LA1LD_0LE1RG_1LB0LB_0RD0RC_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3412_02 : ~halts (TM_from_str "1RB1RC_0RC0LA_1LD0RB_0RA0LE_1LF---_0LD1LG_0LF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3412_03 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RF_0LE0RE_1RG1LF_1LG0LC_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3412_04 : ~halts (TM_from_str "1RB1RE_0LC1RF_---0RD_1RE1RB_1LF0RG_1RC0LG_1LF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

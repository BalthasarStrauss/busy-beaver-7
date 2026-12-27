(* RRBA7_3339.v — 5 machine-checked BB(7) RRBA proofs (shard 3339) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3339_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_1LE1LD_1LF---_1LB0RF_0LG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3339_01 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RF1RD_0LA1RG_1LB1RC_1RB0RC_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3339_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RF_1LE1RE_1RD0LA_0RG0LA_0RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3339_03 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RD_1RE0LA_0RF0LG_1LC1RA_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3339_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LF_0RF0LA_0LF---_1LC0RG_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

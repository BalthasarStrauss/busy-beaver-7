(* RRBA7_3362.v — 5 machine-checked BB(7) RRBA proofs (shard 3362) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3362_00 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD1LF_1RF0LE_1LD1LE_---0RG_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3362_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RA_1LF0LE_1LD0LD_1LA1LG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3362_02 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LG0RD_0RE1RD_0LF0LA_0RC1RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3362_03 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD1LF_1RE0RF_0LF0RE_0LA1LA_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3362_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1RD_0RC1RE_0LF1RE_1LG1LF_0RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

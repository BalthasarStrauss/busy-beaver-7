(* RRBA7_919.v — 5 machine-checked BB(7) RRBA proofs (shard 919) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_919_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0RE0LB_1RF1RE_0LC0RD_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_919_01 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1LG_1LE---_0RB1LF_0LA0LE_0RB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_919_02 : ~halts (TM_from_str "1RB0LC_1LA1RA_1LD1LF_0RE0LG_0LA0RA_---1LG_0LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_919_03 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1LG_1RE---_1LF1RB_1LA0LF_0RD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_919_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RD_0RF0RG_0RC1LD_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_3640.v — 5 machine-checked BB(7) RRBA proofs (shard 3640) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3640_00 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0RC_1RE0RA_1LA---_1LB1LA_0RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3640_01 : ~halts (TM_from_str "1RB1LG_0LC1RA_0LF0LD_1RE0RD_0RB0RD_1LA1LC_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3640_02 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RE0RD_1RE0LF_1RF0RG_1LD0LF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3640_03 : ~halts (TM_from_str "1RB1RC_1RC0LE_1LD0RA_---1LA_0RA0LF_0LG0RB_0RE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3640_04 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LC_1LF0RE_1RF1LB_1RA0RG_0RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

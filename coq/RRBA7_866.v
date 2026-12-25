(* RRBA7_866.v — 5 machine-checked BB(7) RRBA proofs (shard 866) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_866_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RC0LF_1LA1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_866_01 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RA_1RF0RG_0LD1LD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_866_02 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD0LG_1LE1RA_0LA1LE_1RD0LC_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_866_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1LD---_1RG0RD_0RD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_866_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_---0LD_1LE1LF_1RB0LA_1RE1LB_0LD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_1777.v — 5 machine-checked BB(7) RRBA proofs (shard 1777) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1777_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD0LD_1RE0LC_1RF0RE_1RA0LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1777_01 : ~halts (TM_from_str "1RB---_1LC1LD_1RE1LA_1RG0LB_0RD0RF_0RE1LB_0LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1777_02 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RD_1RF0RE_1RB0RC_1RA0LG_0LE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1777_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1LG_1LE0LF_1LA1RE_0LC1LD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1777_04 : ~halts (TM_from_str "1RB1LC_0LC---_0RG1LD_1LE0LA_0RF0LC_1RG1RF_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

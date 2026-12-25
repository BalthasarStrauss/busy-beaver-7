(* RRBA7_009.v — 5 machine-checked BB(7) RRBA proofs (shard 9) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_009_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RE1RD_1LE0RG_0RD0LF_0LB0LA_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_009_01 : ~halts (TM_from_str "1RB---_0LC0LF_1RE0LD_1LB1LA_0RF0RC_0LG1LC_1LE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_009_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RD1LA_1LE0LG_1LF1RE_1RB1LD_0LC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_009_03 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_1RE1LB_0RB0RG_0RC0LG_0RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_009_04 : ~halts (TM_from_str "1RB---_0LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE0RG_1LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

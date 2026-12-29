(* RRBA7_3417.v — 5 machine-checked BB(7) RRBA proofs (shard 3417) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3417_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LE1LD_1RC1RB_---0LF_1LA1LG_0RE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3417_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LE0LD_1RF1LD_1RG0RF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3417_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0RA_1RA1LE_0RE1LD_0LE1LA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3417_03 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RB0LC_1RF0LE_---1LA_1LB0RF_1LC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3417_04 : ~halts (TM_from_str "1RB0RA_0LB0RC_1RD---_0RE1RA_1RF0LF_1LG1LD_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

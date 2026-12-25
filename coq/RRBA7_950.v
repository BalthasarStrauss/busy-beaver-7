(* RRBA7_950.v — 5 machine-checked BB(7) RRBA proofs (shard 950) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_950_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE0LF_1RA1LB_0LC1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_950_01 : ~halts (TM_from_str "1RB0LB_0RC0RD_0LD1RF_0RE0LF_1LC---_1RG0LA_1RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_950_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RD1LC_0LA1LA_1RA1LB_0RB0RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_950_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RA_1LE0LD_0LF1LD_0RB---_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_950_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_1LE1LB_0RD0RB_0RA0LC_0RF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

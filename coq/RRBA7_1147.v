(* RRBA7_1147.v — 5 machine-checked BB(7) RRBA proofs (shard 1147) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1147_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_0LE0RA_0RA0LE_1RA1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1147_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF1LG_1RA0RF_1LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1147_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LG0LD_1RE1LF_1LA0RB_---0RE_0LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1147_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB---_1RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1147_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LG_0RE0LD_1LF0RB_0LC---_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

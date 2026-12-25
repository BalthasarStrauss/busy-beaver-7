(* RRBA7_256.v — 5 machine-checked BB(7) RRBA proofs (shard 256) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_256_00 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1LB_1RA0LE_1LC1RC_---0RG_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_256_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE1RF_1RA0RB_1LA0RG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_256_02 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD1LC_1RE0RF_1LF1LE_0RA0LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_256_03 : ~halts (TM_from_str "1RB---_1LC1RE_0RB0LD_1LB0LG_0RF1RE_1RG1RA_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_256_04 : ~halts (TM_from_str "1RB0RE_0RC0LF_1RD1RA_1LC---_1LF0RA_1LG1LF_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA7_062.v — 5 machine-checked BB(7) RRBA proofs (shard 62) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_062_00 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RD1RC_1LE0LG_1LF---_1LG1LA_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_062_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RF0LD_1LE0RA_1RF0LC_1RG0RA_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_062_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LF1RC_1RF1RG_1LA0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_062_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LG1RC_1RF0LD_1LG0RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_062_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LB1LD_0LE---_0RA1LB_1LE1RG_0RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

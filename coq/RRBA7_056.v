(* RRBA7_056.v — 5 machine-checked BB(7) RRBA proofs (shard 56) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_056_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0LF_---0RE_0RF1LF_1LE1LA_1RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_056_01 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LE1LF_0LF---_0RB1LG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_056_02 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LC_0RF1LE_1RA1LF_0LG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_056_03 : ~halts (TM_from_str "1RB0LC_1RC1RA_1RD1LC_0LE0RE_1RB1LF_0LD1LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_056_04 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LF0LE_1LA1LD_1LG0LB_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

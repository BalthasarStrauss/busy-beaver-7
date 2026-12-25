(* RRBA7_063.v — 5 machine-checked BB(7) RRBA proofs (shard 63) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_063_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LB1LD_0LE---_0RA1LB_1LG1RG_0RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_063_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RC_1LG1LE_1LF1LA_1LA0RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_063_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_1LE---_0LC0RB_1LG0RA_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_063_03 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_063_04 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LD0RC_0LE1LA_1LF---_0RG0LF_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

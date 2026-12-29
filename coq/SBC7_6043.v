(* SBC7_6043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6043_00 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1LA_1LE1RF_0LF0RC_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6043_01 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1LA_1LE1RF_0LF0RC_1RC0LG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6043_02 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1LE_1LE1RF_0LF0RG_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6043_03 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RC_1LD1LE_0LG0LF_1LE1LA_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE1RA_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6043_04 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RC_1LD1LE_0LG0LF_1LE1LA_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE1RA_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6043_05 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RE_1LE1RF_0LF0RG_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6043_06 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LF0RE_0RC1RA_0LG0LC_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RF0LE_0LC1LA_0RG0RC_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6043_07 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LF0RE_0RC1RA_0LG0LC_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RF0LE_0LC1LA_0RG0RC_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6043_08 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LF0RE_0RC1RA_0LG0LC_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RF0LE_0LC1LA_0RG0RC_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6043_09 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LF0RE_0RC1RA_0LG0LC_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RF0LE_0LC1LA_0RG0RC_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6043_10 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LF0RE_0RC1RA_0LG0LC_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RF0LE_0LC1LA_0RG0RC_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6043_11 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LF0RE_0RC1RA_0LG0LC_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RF0LE_0LC1LA_0RG0RC_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_6043_12 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LE_0LA1RA_1LF0RG_1RG0LC_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;0] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6043_13 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LF_0LG0LA_0RC0LD_0RG1LA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RF_0RG0RA_0LC0RD_0LG1RA_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6043_14 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RA_0RA0LE_0LG1LF_1LE0RD_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LA_0LA0RE_0RG1RF_1RE0LD_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

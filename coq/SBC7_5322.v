(* SBC7_5322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5322_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LB0LF_1LB0LA_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1RB0RF_1RB0RA_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5322_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1RD_1LB0LE_1RC1LF_0LG0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5322_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1RD_1LB0LE_1RC1LF_1LG0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5322_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1RD_1LB0LE_1RC1LF_1LG0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5322_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1RD_1LF0LE_1RC1LF_0LG0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5322_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1RD_1LF0LE_1RC1LF_1LG0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5322_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1RD_1LF0LE_1RC1LF_1LG0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5322_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1RD_1LG0LE_1RC0RF_0LD---_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5322_08 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1RD_1LG0LE_1RC0RF_0LD---_1RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_5322_09 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_0LB1LC_0RF1RG_---0LB_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5322_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1RD_1RG1LE_0RA0LF_0LD1LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5322_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1RD_1RG1LE_0RA0LF_0LD1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5322_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1RD_1RG1LE_0RA0LF_0LD1LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5322_13 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE0RC_0LF0LG_0RA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE0LC_0RF0RG_0LA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5322_14 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE0RC_0LF0LG_0RA0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE0LC_0RF0RG_0LA0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7_3088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3088_00 : ~halts (TM_from_str "1RB0LE_0LC---_1LF1LD_0RA1RG_1LC0RF_1RD1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3088_01 : ~halts (TM_from_str "1RB0LE_0LC---_1LF1LD_1RA0RC_0RG0RB_1RG0LA_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3088_02 : ~halts (TM_from_str "1RB0LE_0LC---_1LF1LD_1RA0RC_0RG0RB_1RG0LA_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3088_03 : ~halts (TM_from_str "1RB0LE_0LC---_1LF1LD_1RA0RC_0RG1LF_1RG0LA_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3088_04 : ~halts (TM_from_str "1RB0LE_0LC---_1LF1LD_1RA0RC_0RG1LF_1RG0LA_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3088_05 : ~halts (TM_from_str "1RB0LE_0LC---_1RA0LD_1LC0LF_1RC1RF_0RG1RD_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3088_06 : ~halts (TM_from_str "1RB0LE_0LC---_1RA0RD_1LE1RG_1RF1LE_1RD1LA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3088_07 : ~halts (TM_from_str "1RB0LE_0LC---_1RB1LD_1LE0RE_0LF1RG_1RG1LB_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1LB1RD_1RE0LE_0RF1LG_1LG1RB_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3088_08 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0LD_1LC1LE_0RA1RF_1LD0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3088_09 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0LD_1LC1LE_0RA1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3088_10 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0RC_1RE1RF_1LF0RA_1RD0LG_1LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3088_11 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0RC_1RE1RF_1LF0RA_1RD0LG_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3088_12 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LD_0RA0RG_1LF0LD_1RG0LE_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3088_13 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LD_0RA0RG_1LF1LD_1RG0LE_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3088_14 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LD_0RA0RG_1LF1RB_1RG0LE_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

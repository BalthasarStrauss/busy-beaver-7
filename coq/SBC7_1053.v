(* SBC7_1053.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1053) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1053_00 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RB_0LE0RA_1LF1RE_1RD0LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=101110 d1a=1011 *)
Lemma sbc7_1053_01 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RB_1LE0RE_0RB0LF_1LG0LD_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1053_02 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RE_1LE0RA_0RF0RC_1LG0LF_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1053_03 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LE_0RF0RC_0RC0LF_1RG1LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_1053_04 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LE_0RF0RC_0RC0LF_1RG1LC_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_1053_05 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LE_0RF0RC_1LB0LF_1RG1LC_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1053_06 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RA_0RB0RE_0LF0RB_0LG1LF_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1053_07 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RA_0RB0RE_0LF0RB_0LG1LF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_1053_08 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RB_1RC1RE_1LF1RA_1LG0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LB_1LC1LE_1RF1LA_1RG0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_1053_09 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RD_1RC1RE_1LF1RA_1LG0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LD_1LC1LE_1RF1LA_1RG0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_1053_10 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RF_1RB0RE_1LC0LE_1RA1LG_0LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_1053_11 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RG_1RB0RE_0LF0LF_1LC1LD_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1053_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LB1RA_0RG0LE_0LB1LF_1RG0LE_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_1053_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LB1RA_1LB1RE_1LF0RB_0LD0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1053_14 : ~halts (TM_from_str "1RB---_1RC1RD_1LB1RE_1RA1LE_0RG0LF_0LD1LB_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

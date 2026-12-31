(* SBC7_16629.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16629) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16629_00 : ~halts (TM_from_str "1RB1RB_0RC0RE_1RD1LE_1LA0LB_1LF0RD_0LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_1LD1RE_1RA0RB_1RF0LD_0RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16629_01 : ~halts (TM_from_str "1RB1RB_0RC0RF_0LD0RE_1RC1LD_0LF1LC_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16629_02 : ~halts (TM_from_str "1RB1RB_0RC0RF_0LD0RE_1RC1LD_1LF1LC_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_03 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0LC_0LE1LD_1RE1RB_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_04 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0LC_0LE1LD_1RF1RB_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16629_05 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0RA_0RE0LC_1RG1LF_0LD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16629_06 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1RE_0LE1RF_1RF1LD_0RA0LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_07 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_0LE1RA_1LC1RE_0LB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_08 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_09 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_1LC1RA_1LC1RD_0LB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_10 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_11 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RD0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_12 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_1LC1RA_1LC1RE_0LB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_13 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16629_14 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_1LE1RA_1LC1RE_0LB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

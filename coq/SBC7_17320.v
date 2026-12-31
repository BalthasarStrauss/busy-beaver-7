(* SBC7_17320.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17320) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17320_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LE0RD_0RA0LB_1RF0LF_0RA1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17320_01 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LE0RD_0RA0LB_1RF0LF_0RA1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17320_02 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RA0LD_1LE0RF_0LC1RG_1RE---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17320_03 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RA0RD_1RE0LE_1LF1RF_0RC0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17320_04 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_0LB0RE_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17320_05 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_0LC0RE_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17320_06 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_0RA1RE_1RF1LD_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17320_07 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_1LB0RE_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17320_08 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_1LC0RE_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17320_09 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LB_1RB0RE_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17320_10 : ~halts (TM_from_str "1RB1RG_1LC1RC_0LD1RC_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17320_11 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RD0LB_0RA0LE_1LF0RD_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_17320_12 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LF0RD_---1LE_0LB0LF_1RG0LE_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_1RF0LD_---1RE_0RB0RF_1LG0RE_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_17320_13 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LF0RD_---1LE_0LB1RG_1RD0LE_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_1RF0LD_---1RE_0RB1LG_1LD0RE_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17320_14 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LF0RD_0RF0RE_1RC0RB_1RA0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

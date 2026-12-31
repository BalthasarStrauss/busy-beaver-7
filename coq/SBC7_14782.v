(* SBC7_14782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14782_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG1RA_0LD0RE_0RF---_0RB1LC_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14782_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RD0LB_0RA0LE_0LF---_1RC1RB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14782_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RD0LB_0RA0LE_0LF---_1RG1RB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14782_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RD0LB_0RA0LE_1LF---_1RA0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14782_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RD0LB_0RA0LE_1LF---_1RC0LB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14782_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RD0LB_0RA0LE_1LF---_1RC0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14782_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RD0LB_0RA0LE_1LF---_1RF0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14782_07 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RD0LB_0RA0LE_1LF---_1RG0LB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14782_08 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RE0LD_0LC---_0RB1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14782_09 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RE0LD_0RB---_0RB1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14782_10 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RE0RA_0RB---_0RB1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14782_11 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RE1RA_0LC---_0RB1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14782_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RF0LD_1LE1RB_1RE1RC_---1LA_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14782_13 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LB_1RE1RC_1LA0RF_0RA1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14782_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD1LC_1RF0LE_0RA0LC_1RB---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

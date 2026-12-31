(* SBC7_17990.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17990) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17990_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RA0LD_1LE0RA_0LC0LD_1RG0LD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17990_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE0LB_0RB1RB_1RG1RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17990_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0RE0LB_1LB0RB_1RA1RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17990_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RG0RA_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17990_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RD_0RA1RA_0LE1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100100 d1=101001 d1a=101 *)
Lemma sbc7_17990_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0LB_1LC1LG_1RA0RG_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F F [0] [0] [1;0;1] [0] [1;0;0;1;0;0] [1;0;1;0;0;1] [1;1;0;1;0;0] [1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17990_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_0RE1RF_0LB0LF_0RG0RE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_17990_07 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1RC0RE_1RF0LB_1RG0RG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G E [1] [0] [0;1] [0] [1;0;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17990_08 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB0LE_1RB0LF_1RF1RA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17990_09 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB0LE_1RB0LF_1RF1RE_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17990_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LC_1RF0RE_1RB0LD_1LG0RA_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17990_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE0LB_0LB0RF_1RB0RF_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17990_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LG_0LD0RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17990_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_1LD0LB_0LB0RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17990_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_1LC1RA_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

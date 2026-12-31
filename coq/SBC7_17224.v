(* SBC7_17224.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17224) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17224_00 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RE0LD_0LC1LF_1RC0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17224_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RE0LD_0LC1LF_1RC1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17224_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RE0LD_0LC1LF_1RC1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17224_03 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RF0LE_1LD0LC_0LE1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17224_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RF0LE_1LD0LE_0LD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17224_05 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RC0LE_0LG1RF_0LD---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17224_06 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0LB_1RE0LF_0LA0RA_1LD0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17224_07 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0LF_1LE0LA_1RF1LE_0RB0LD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17224_08 : ~halts (TM_from_str "1RB1RF_1RC1LA_0LD1RA_0LB1LE_0LA1LD_---0RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17224_09 : ~halts (TM_from_str "1RB1RF_1RC1LA_0RD1RE_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17224_10 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LB0RD_1LE1LC_1RA0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17224_11 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LB0RD_1LE1LC_1RA0RG_1RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17224_12 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD1RE_1LC---_0LG1LF_1LG0LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_17224_13 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0LF1LE_0RA1RG_1RG0LB_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_17224_14 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0LF1LE_0RA1RG_1RG0LB_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

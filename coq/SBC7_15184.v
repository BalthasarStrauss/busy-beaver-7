(* SBC7_15184.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15184) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15184_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RB0LD_1LE0LD_1RB0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15184_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RC0LD_0LE0LF_1RA1RB_1RE1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15184_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_1RB---_1RA1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15184_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LE1LA_1LC1RA_1RA1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15184_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_1LE1LA_0RF0LG_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15184_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_1LE1LA_1RF1LC_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=00 d1a=01 *)
Lemma sbc7_15184_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LD_0RE1LF_1LA---_1LB0RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [0] [1] [0] [1;0] [0;0] [1;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=00 d1a=01 *)
Lemma sbc7_15184_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LD_1RE1LF_0RF---_1LB0RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [0] [1] [0] [1;0] [0;0] [1;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_15184_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_15184_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RA0LB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_15184_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_15184_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RA0LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15184_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_0RE0LB_0LB1LA_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15184_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_1LC0LB_---1LA_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15184_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_1LC0LB_0RB1LA_1RA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

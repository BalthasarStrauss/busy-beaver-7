(* SBC7_17298.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17298) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RG_1RF---_1RE1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RG_1RF---_1RF0RB_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RG_1RF---_1RF1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1LE0RB_1RE1RF_1RD---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17298_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1LE0RB_1RE1RF_1RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1LE0RB_1RF---_1RD1RF_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17298_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1LE0RB_1RF---_1RG1RF_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17298_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1LE0RG_1RE1RF_1RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17298_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1LE0RG_1RF---_1RG1RF_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17298_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1RE0RG_1RF0RA_0RE0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [0] [0] [1;0] [1;1] [0;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17298_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_1RE0RG_1RF0RB_0RE1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC---_0LF0RB_1RF1LA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC---_0LF0RB_1RF1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC---_0LF0RD_1RF1LA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17298_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC---_0LF0RD_1RF1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

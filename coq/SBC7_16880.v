(* SBC7_16880.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16880) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16880_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LF1LD_1RE1RD_---0LF_1RA1LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16880_01 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LG0RA_0LE0RF_1RF0LF_0RB---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16880_02 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RG0LD_0LE1LC_1RF1RA_1RD---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_16880_03 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LA1RD_1LB0LE_---0LF_0RD0RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_04 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1LA1RE_0RC0RF_0LE0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_05 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1LA1RE_0RC0RF_1RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1LA1RE_0RC0RF_1RD0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_07 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1LA1RE_0RC0RF_1RE0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_08 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1RE---_0RC0RF_1RB0RG_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_09 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1RE---_0RC0RF_1RG0RG_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_10 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1RE1RE_0RC0RF_0LE0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_11 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1RE1RE_0RC0RF_1RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16880_12 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1RE1RE_0RC0RF_1RD0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16880_13 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF1LD_1RE1RA_---0LF_1RA1LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16880_14 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF1LD_1RE1RD_---0LF_1RA1LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

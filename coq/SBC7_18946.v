(* SBC7_18946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18946_00 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD0LB_1RE1RF_1RF---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18946_01 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD0LD_0RE0RF_1LB1RC_0LE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18946_02 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RA1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18946_03 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RC_---0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18946_04 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RF_1RD0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18946_05 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD1LB_0RE1LG_1LF1RC_0LC0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18946_06 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD1LB_0RE1LG_1LF1RC_0RC0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18946_07 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_0LB0LG_0RA0LD_0RE---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18946_08 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_0LB0LG_0RA0LF_0RE---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18946_09 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_0LB0LG_0RA0LF_0RE---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18946_10 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_0LB0LG_0RA0RA_0RE---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18946_11 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_0LB0LG_0RA0RA_1LB0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18946_12 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_0LB0LG_0RA0RA_1LB0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18946_13 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_0LB1LG_0RA0RA_0RE---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18946_14 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_0LB1LG_0RA0RA_0RE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7_18084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18084_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_0RA0RD_0LF1RC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18084_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_0RA0RD_1LC1LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18084_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RG_1RE---_0RA0RF_1RC0RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18084_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1RF_---1RE_1RF0RC_1LA0RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18084_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RF_0LB1RE_1LF0RG_0RE0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18084_05 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RE0RB_0LC0RE_0RF0LE_1RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_18084_06 : ~halts (TM_from_str "1RB0LC_1LC0LG_1LD0LB_1LE1RF_1RF---_1RG0RA_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18084_07 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LD1RD_1RA0RE_1LF0RG_1LG---_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18084_08 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_1RE1RA_0RG0RF_0RB1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18084_09 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_1RE1RA_1RG0RF_0RB1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18084_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1LA_1RF1LA_1RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18084_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_0RE0RA_---0LF_0RG1LC_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18084_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LC_0RB0LG_0RF---_0LA0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18084_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RF0LD_0LE1RC_1RF1LC_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18084_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LB1LG_1LF0RA_0RD0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

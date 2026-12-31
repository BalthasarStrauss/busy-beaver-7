(* SBC7_20176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20176_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_0LE0RG_1RC1RA_0RE1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20176_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_0RE0LB_1LA0RG_1LC0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20176_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_0RE0LB_1LA1RG_1LC0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20176_03 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LB0RA_1LE0LA_1RF0LD_---0RA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20176_04 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20176_05 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20176_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LG0RA_0LE---_0LF0RF_0RB1LC_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20176_07 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LG0RA_0LE---_1LC0RF_0RB0RD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20176_08 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LB0RA_1LE0LA_1RF0LD_---0RA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20176_09 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LC0RA_1LE0LA_1RF0LD_---0RA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20176_10 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD1RD_0RF0LE_1LA1LD_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20176_11 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1RE---_0RC0RF_1RB0RG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20176_12 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA0LB_1RE1RF_0LD0RD_0RC0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_20176_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_1RE1RC_1LD1RG_0RG0LC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20176_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LD_1RF1LE_1LC1RC_0RG0RF_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

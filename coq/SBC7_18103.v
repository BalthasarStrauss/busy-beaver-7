(* SBC7_18103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18103_00 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA1RA_1LE0LG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18103_01 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA1RA_1RE1LG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18103_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0RB_1RA0RF_0LF1LC_1LG0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18103_03 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF0RD_1LB1RG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18103_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1RD_1RE1RA_0LF0RD_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18103_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_0LC0LC_1RG---_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18103_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_1RE0LC_1RG---_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18103_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LA0RG_1LA0LE_1RD---_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18103_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RC---_1LA1RA_0LF1LG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18103_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RC---_1LA1RA_0LF1LG_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18103_10 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RD1LB_0RA1LD_0RF0RG_1RC---_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18103_11 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LA1LD_0RA0RF_0RB1RC_1RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18103_12 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RD_0RG0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18103_13 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RE_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18103_14 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD0RC_1LA0RG_0LF---_1LA0LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

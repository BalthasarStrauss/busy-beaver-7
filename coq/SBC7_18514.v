(* SBC7_18514.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18514) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18514_00 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0LA---_0RF1LB_1LB1RC_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18514_01 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0LA---_0RF1LB_1LG1RC_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18514_02 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0LA---_0RF1LB_1LG1RC_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18514_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0RB0RD_1LA0LF_0LC---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18514_04 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0RB0RD_1LA0LF_0LC---_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=101010 d1=100010 d1a=1 *)
Lemma sbc7_18514_05 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF1RD_1LA1LD_0LB---_1RF1LC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [0] [1] [0] [1;0;1;0;1;0] [1;0;0;0;1;0] [1;1;1;1;1;1] [1] [1;0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18514_06 : ~halts (TM_from_str "1RB0LE_0LC1LC_1RE1RD_0LA0RG_0RF1LB_1LB1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18514_07 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RE0RD_0RC---_1LA0RF_0LG0LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18514_08 : ~halts (TM_from_str "1RB0LE_0LC1RB_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18514_09 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RG1LD_0RE---_1LA1RF_1LA0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18514_10 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RD0LC_1LA0RF_1RF0LC_0RB1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18514_11 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RE0LD_0LB1LE_1RF0RA_0RG1RC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18514_12 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LA1LD_0RA0RF_0RB1RC_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18514_13 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA0RB_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18514_14 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_0RB0LB_1LA0LG_1RD0LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

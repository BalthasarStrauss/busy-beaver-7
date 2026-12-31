(* SBC7_18006.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18006) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18006_00 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RA_0LG0LE_0RG0LF_1LD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18006_01 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD0LG_1LB0RE_1RF---_1LC0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18006_02 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RA_0LF0LE_0RF0LC_1RF0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18006_03 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LC_1RE1RG_1RF0RF_0RG1RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18006_04 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LG_1RE1RC_0RF1RF_1RA0RE_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18006_05 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LG_1LE0RA_1RF0LB_1RD0RG_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18006_06 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RE_1LE0LG_1RF1RD_0RA0RG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18006_07 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LG_1RE1RC_0RF1RF_1RA0RE_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18006_08 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0LB_0RF1RG_1LD0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_18006_09 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LA_1LE1RG_1RD1LF_0RD1LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18006_10 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD0LD_0RE0LD_1RF---_1LB0RA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18006_11 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE0RG_1LA0RF_1RD1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18006_12 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RC_1LE---_1RF0RF_0LF1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18006_13 : ~halts (TM_from_str "1RB0LC_0LA1LF_0LD1LC_1RE1RG_0RB---_1RD0RD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18006_14 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_1LB1RE_1RF0RG_0RD0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

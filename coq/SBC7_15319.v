(* SBC7_15319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15319_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RG_0LA0RF_0LC0LA_---0RC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15319_01 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RG_0LA0RF_0RB0LA_---0RC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15319_02 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD---_1LE1RF_0LA1LA_0RC0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15319_03 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD---_1RE1RF_0LA0LE_0RC0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15319_04 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RE_1LE1RG_0LG1LA_---1LE_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15319_05 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1RF_1RE0LA_1LD---_0RC0RG_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15319_06 : ~halts (TM_from_str "1RB1LA_1RC0LG_0LD0RB_0LA1RE_1RF---_1LA1RG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15319_07 : ~halts (TM_from_str "1RB1LA_1RC0LG_0RD---_1RE0RC_1LF1RG_0LA1RF_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15319_08 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD---_1RE1RG_1RF0LA_0LE0RB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15319_09 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD1RG_0RE1RF_1LF0RC_0LA---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15319_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RF_0RA1LE_1RD0LC_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15319_11 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1LE_1LC0RF_0LA1RD_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15319_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RF_0RE1LC_0LC1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15319_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RG_1RE1LC_1RA0RF_0RB0LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_15319_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_0RD0RB_1RE0RF_1RF0LE_1LD1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D F [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

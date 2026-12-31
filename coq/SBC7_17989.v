(* SBC7_17989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17989_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1LF1RA_1LC1RG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17989_01 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0LD_0RE0LG_1LF0RA_1RC0LF_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_17989_02 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0RB_1RE1LG_0RB1RA_1LA1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17989_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RD0LB_0LA0LE_1RE0RF_1RG1RD_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17989_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_0RE0RF_0LC0RA_1RE1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17989_05 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_0RE0RF_0LB0RA_1RG0LA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17989_06 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LD_1RE0LG_0RF0LG_0LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=11001 d1=01001 d1a=01 *)
Lemma sbc7_17989_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1LA0LB_1RF1RE_0RB0RG_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [0] [1] [1;1;0;0;1] [0;1;0;0;1] [0;1;1;1;0] [0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17989_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_0RC0RG_1RC0LF_1RG0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17989_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1RC1RF_0RG1LD_0RA0LF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17989_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0LB1RB_0RG1RF_1RA0RC_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=001 *)
Lemma sbc7_17989_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_1RE1RB_0RB0RG_1RE1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17989_12 : ~halts (TM_from_str "1RB---_1LC0RF_0RB0LD_1LE0LD_1RB0LD_1RG1RA_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17989_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LC0RA_1RG1LF_0LC1RG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17989_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RA0LD_0LE1RD_1RC1RB_1RB1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

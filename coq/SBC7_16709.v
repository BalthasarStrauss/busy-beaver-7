(* SBC7_16709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16709_00 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RF0LF_1LD1LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16709_01 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RF0LF_1LD1LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16709_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_0LA0RE_0RF0LF_1LD1LB_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16709_03 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LE_1LC0RF_0RD1LG_0RA1LF_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16709_04 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LE_1LC0RF_1RF1LG_0RA1LF_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16709_05 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RF_1LE1RG_1RA0LF_1LE1RD_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16709_06 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RG_0LE0LE_0LF1LE_1RF1RC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16709_07 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RG_0LE0LE_0LF1LE_1RG1RC_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16709_08 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RG_0LE0RC_1LF1RE_1RA0LE_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16709_09 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RG_1LE0RC_1RA0LF_1LE1RD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16709_10 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RG_1LE0RC_1RA0LF_1LE1RF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16709_11 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RG_1LE1RF_1RA0LD_1LE0RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16709_12 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RD_1RE1LG_0RF---_1LG1RA_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16709_13 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE0LE_0RF1RG_1LC1RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16709_14 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

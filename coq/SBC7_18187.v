(* SBC7_18187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18187_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LB0RF_0RA1LD_1RG1RF_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18187_01 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0RB_1LA1LB_1RF1RE_1LB0RG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18187_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_0RA1LE_1LB0RG_0RD0RE_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18187_03 : ~halts (TM_from_str "1RB---_1LC0LE_---0RD_1RB1LE_0LF0RG_1RD0LD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18187_04 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LB_1RE1LD_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=0101 *)
Lemma sbc7_18187_05 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LB_1RF0LE_1RC0LA_0RG0RF_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18187_06 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1RD_0RA1LB_1LB0RF_1RG1RF_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18187_07 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LB_1RB0LB_0RF1RE_0RD0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18187_08 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0LE1RD_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18187_09 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LA0RD_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18187_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1LB1LA_1LB0RF_0RC0RG_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18187_11 : ~halts (TM_from_str "1RB---_1LC0LE_1RF0LD_1RE0LD_0RF0RC_0LG1RA_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18187_12 : ~halts (TM_from_str "1RB---_1LC0LE_1RG0LD_1RA0LG_0LD0RF_1RC0RA_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18187_13 : ~halts (TM_from_str "1RB---_1LC0LE_1RG1LD_0RB0LE_1LF0RC_1LA0LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18187_14 : ~halts (TM_from_str "1RB---_1LC0LE_1RG1LD_0RD0LE_1LF0RC_1LA0LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

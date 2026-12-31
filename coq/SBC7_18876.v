(* SBC7_18876.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18876) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_00 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RB_0RA0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_01 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RB_0RA1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_02 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RB_1LB1RF_1LD---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_03 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RB_1LB1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_04 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_0LC0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_05 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_0RA0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_06 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_0RA1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_07 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1LB0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18876_08 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1LB1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18876_09 : ~halts (TM_from_str "1RB0RB_1RC---_0LC1RD_0RE1LF_1LF1RG_0LG1RA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18876_10 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RF_0LF1RA_0RG0LC_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18876_11 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RF_0LF1RA_1RG0LC_0LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18876_12 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RG_0LF0RA_0LA0LG_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18876_13 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RG_0LF0RA_0LG0LG_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18876_14 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RG_0LF0RA_1RE0LG_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7_15086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_00 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD---_1RB0LE_1LD1RE_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_01 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RE_1RB0LC_0LB---_1LB1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_02 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RE_1RB0LC_0LB---_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_03 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RE_1RB0LC_1LD---_1LB1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_04 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RE_1RB0LC_1LD---_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_05 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD---_1LE1RD_1RB0LD_1LB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_06 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD---_1LE1RD_1RB0LD_1RG1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_07 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_0LA0LE_0LF1LE_1RA1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_1LE1RD_1RA0LD_1LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15086_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_1LG1LE_0RA1LE_0RG0LD_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G E F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_10 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_1RA0LE_1LD1RE_1LA1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_15086_11 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD0RA_1LF1RE_0RD---_0LG0RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15086_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1LD_0RB1LE_0LG0RA_0RB---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15086_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1LD_0RB1LE_0LG0RA_0RC---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15086_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD---_1LE0LD_0LF1LE_1RA1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

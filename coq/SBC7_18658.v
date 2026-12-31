(* SBC7_18658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18658_00 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC1RA_1LA0LF_0LD1LG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18658_01 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC1RA_1LF0LG_---0LE_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18658_02 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC1RG_1LA0LF_0LD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_18658_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD---_0RB1LA_1LD0LC_0RG0RD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18658_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0LG_0RF0LA_1LA1RE_1RG---_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_18658_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RB_---1LA_0LF1RG_0RA1RC_1LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_18658_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RB_1LG1LA_0LF0RD_0RA1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_18658_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RB_1LG1LA_0LF1RD_0RA1RC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_18658_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RE_1LA1RD_0RG0LD_0RB---_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18658_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_---1RE_1LA1RC_1RE1RG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18658_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_1LA1RD_---0LD_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18658_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_1LA1RD_1RC0LC_0RG0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18658_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1LC_1RA1LA_1RB0LC_0RD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18658_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RG_---0LE_1LA1RE_1RG0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18658_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RG_1RE0RC_1LA1RC_1LE---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

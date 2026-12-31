(* SBC7_18343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18343_00 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0LE_1RE---_0RF1LB_1LG1RC_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18343_01 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0LE_1RE---_0RF1LB_1LG1RC_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18343_02 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0LE_1RE---_0RF1LB_1LG1RC_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_18343_03 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD0LE_1RE---_0RF1LB_1LB1RC_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18343_04 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD0LE_1RE---_0RF1LB_1LB1RC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18343_05 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD0LE_1RE0RD_0RF1LB_1LB1RC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18343_06 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD0LE_1RE0RD_0RF1LB_1LB1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18343_07 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD0LE_1RE0RD_0RF1LB_1LB1RC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18343_08 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD0LE_1RE0RG_0RF1LB_1LB1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18343_09 : ~halts (TM_from_str "1RB0LC_0LA1RC_0RD0LF_1RE---_1RF0LF_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18343_10 : ~halts (TM_from_str "1RB0LC_0LA1RC_1RD0RG_1RE0LE_0LF0RC_1LA1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18343_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LC_1RE1RG_0RF0RD_1RC0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18343_12 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LC_1RE1RG_0RF0RD_1RC0RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18343_13 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LC_1RE1RG_0RF0RD_1RC1RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18343_14 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RF_0RA1LF_---1RG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7_16821.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16821) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01010 d1=11010 d1a=1 *)
Lemma sbc7_16821_00 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LG_1LE0RF_0LA0LE_1RG0LE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;1;0;1;0] [1;1;0;1;0] [0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16821_01 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RA_0RE0RC_1RF0LG_0LE1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16821_02 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RG_1LE0RE_1RC0LF_0LA0LD_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16821_03 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RG_1RE0RF_1LF0RC_1RA0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16821_04 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1LG_0RE0RG_1LF0LE_0LA1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16821_05 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1LG_1RE0RG_0LE0LF_0LA1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16821_06 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16821_07 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD---_0RE0LD_1LF1RG_1LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16821_08 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD---_0RE0LD_1LF1RG_1LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16821_09 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD0LG_0RE0LG_1RF---_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16821_10 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD0LG_0RE1LB_1RF---_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16821_11 : ~halts (TM_from_str "1RB1RD_0RC0LA_0RD---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16821_12 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LA---_0RE0LD_1LC1RF_0RG1RC_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16821_13 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LA---_0RE0LD_1LF1RG_1LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16821_14 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LA0RD_0RE0LD_1LC1RF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

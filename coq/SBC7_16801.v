(* SBC7_16801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16801_00 : ~halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE0RF_0LC0LB_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16801_01 : ~halts (TM_from_str "1RB1RD_0LC---_1RC0RD_1LE1RG_1LF0LA_1RA0LD_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16801_02 : ~halts (TM_from_str "1RB1RD_0LC---_1RC0RD_1LE1RG_1LF1LE_1RA0LD_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16801_03 : ~halts (TM_from_str "1RB1RD_0LC---_1RC1RD_0RE0RG_1LF0LE_0LC1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16801_04 : ~halts (TM_from_str "1RB1RD_0LC---_1RE1LD_0LE0RF_0RF0LB_1LB1RG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LE1RD_0RE0LF_0LF0RB_1RB1LG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16801_05 : ~halts (TM_from_str "1RB1RD_0LC---_1RE1LD_0LE0RF_0RF0LB_1LB1RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LE1RD_0RE0LF_0LF0RB_1RB1LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16801_06 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0LA0RD_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16801_07 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0LA0RD_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16801_08 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0LA0RD_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16801_09 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0LA0RD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16801_10 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0LA0RG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16801_11 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1LD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16801_12 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1LF_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16801_13 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1LF_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_16801_14 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

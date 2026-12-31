(* SBC7_14532.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14532) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14532_00 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1LF_1LF0LE_0RA0LC_1RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14532_01 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0LE_1RE0LB_1LC0LF_0RA1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14532_02 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0LE_1RE0RA_1LC0LF_0RA1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14532_03 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LC_1RE1RF_1LD---_0LA1LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14532_04 : ~halts (TM_from_str "1RB0RB_0LB0RC_0RD---_0RE1LF_1LC1RG_0LG1RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14532_05 : ~halts (TM_from_str "1RB0RB_0LB0RC_0RD---_0RE1LF_1LF1RG_0LG1RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14532_06 : ~halts (TM_from_str "1RB0RB_0LB1LC_1LD0LA_1LE0RF_0RD---_0RG1RF_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RB1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14532_07 : ~halts (TM_from_str "1RB0RB_0LB1RC_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14532_08 : ~halts (TM_from_str "1RB0RB_0LB1RC_0RD0RA_1RE0LF_0LF1RG_1LD1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14532_09 : ~halts (TM_from_str "1RB0RB_0LB1RC_0RD0RA_1RE0LF_1LD0RG_1LD1RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14532_10 : ~halts (TM_from_str "1RB0RB_0LB1RC_0RD0RA_1RE0LF_1LD0RG_1LD1RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14532_11 : ~halts (TM_from_str "1RB0RB_0LB1RC_0RD0RA_1RE0LF_1LD1RG_1LD1RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14532_12 : ~halts (TM_from_str "1RB0RB_0LC---_0LA1LD_1RE0RG_1LD0RF_1RD0RB_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14532_13 : ~halts (TM_from_str "1RB0RB_0LC---_0LD1RD_0RE0LD_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14532_14 : ~halts (TM_from_str "1RB0RB_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

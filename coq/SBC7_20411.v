(* SBC7_20411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20411_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB---_0LE1LD_1RF1RG_1RA0RE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20411_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_1RG0LE_0LC0LA_0RA1RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20411_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LB0RE_0LB0LG_1RA1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20411_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LC0LD_---1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20411_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LC1RD_---1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20411_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0LA_0RB1LE_0LD1LF_0LB0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0RA_0LB1RE_0RD1RF_0RB0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20411_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD---_0LD1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20411_07 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0RE_1LA1LG_---1LF_1LC0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20411_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_1LA0RF_---1LB_1LG1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20411_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_1LA0RF_1LG1LB_---1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20411_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_1LA1RE_0RF1LB_1LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20411_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_1LA1RE_1RF1LB_1RG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20411_12 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LD_1LA1LF_---1LB_1RA1RC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20411_13 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RF_1RE---_1LB1RE_1RG0RA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20411_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD---_0LF0LE_1RG1LD_1RE0RC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

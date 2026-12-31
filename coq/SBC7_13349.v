(* SBC7_13349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13349_00 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD1RB_1RE1LD_---1LF_0RB0LA_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13349_01 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD1RF_0LE1LD_1RB1RF_0RA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13349_02 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD1RF_0LE1LD_1RE1RF_0RA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13349_03 : ~halts (TM_from_str "1RB0LB_1RC0RG_0RD1LF_0RE0RC_1LB1RB_---0LA_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13349_04 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0LE_1LE0LA_0RA0RF_1RA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13349_05 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1LA_1LA0LE_0LD0LF_0RE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1RA_1RA0RE_0RD0RF_0LE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13349_06 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1LA_1LA0LE_0LD0LF_1LA---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1RA_1RA0RE_0RD0RF_1RA---_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13349_07 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0LE_0LC---_0LF1LE_1RF1RB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_13349_08 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF1RB_1LD0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13349_09 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LB1RD_1RE1LA_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13349_10 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LB1RD_1RE1LA_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13349_11 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD1RD_1RE1LA_---0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13349_12 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD1RE_1RE1LA_---0RF_0RA0RG_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13349_13 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LB1LF_---0LE_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=01 *)
Lemma sbc7_13349_14 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LD0RF_0LF0RE_1LD1RA_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

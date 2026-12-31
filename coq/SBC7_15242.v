(* SBC7_15242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15242_00 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0RA_1RF0LE_1LF0LC_0LC0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15242_01 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD---_0RE0RA_0LF0LD_0LA0RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15242_02 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD---_0RE0RA_0LF0LE_0LA0RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15242_03 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD---_0RE0RA_0LF0LF_0LA0RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15242_04 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD---_0RE0RA_0LF0LF_0LA1RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15242_05 : ~halts (TM_from_str "1RB1LA_0LA0LC_0RE1LD_1RE1LA_---0RF_1RG1LA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15242_06 : ~halts (TM_from_str "1RB1LA_0LA0LC_0RE1LD_1RE1RF_---0RF_1RG1RB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15242_07 : ~halts (TM_from_str "1RB1LA_0LA0RC_0LD0RA_1RE1LF_1LE1LD_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_0RD0LA_1LE1RF_1RE1RD_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15242_08 : ~halts (TM_from_str "1RB1LA_0LA0RC_0LD1LB_1RE0RE_1LF1RG_---1RE_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15242_09 : ~halts (TM_from_str "1RB1LA_0LA0RC_0LD1LB_1RE0RG_1RF0LB_1RB0RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15242_10 : ~halts (TM_from_str "1RB1LA_0LA0RC_0LD1LB_1RE0RG_1RF1RF_1RB0RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15242_11 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_0RD1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_0LD1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_15242_12 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_1LF1LF_1LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_1RF1RF_1RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15242_13 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_1RB1LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_1LB1RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F C [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15242_14 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_0RA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_0LA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

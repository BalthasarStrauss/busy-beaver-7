(* SBC7_15711.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15711) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15711_00 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD0LA_1LD1LE_0RF1LG_1LB0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD0RA_1RD1RE_0LF1RG_1RB0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_15711_01 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LA_1LE0RG_1LB---_0LG0LA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RA_1RE0LG_1RB---_0RG0RA_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [0;0;1] [1] [0;0;0;1;1;1] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_15711_02 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LA_1LE0RG_1LB---_0LG0RF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RA_1RE0LG_1RB---_0RG0LF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_15711_03 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LA_1LE0RG_1LB---_1LA0LA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RA_1RE0LG_1RB---_1RA0RA_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_15711_04 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LA_1LE0RG_1LB---_1LB0LA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RA_1RE0LG_1RB---_1RB0RA_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_15711_05 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LA_1LE0RG_1LB---_1LB0LA_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RA_1RE0LG_1RB---_1RB0RA_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_15711_06 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LA_1LE0RG_1LB---_1LB0LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RA_1RE0LG_1RB---_1RB0RA_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15711_07 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LC_1LD1LE_0RF0LG_1LB0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RC_1RD1RE_0LF0RG_1RB0RA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15711_08 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LC_1LD1LE_0RF1LG_1LB0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RC_1RD1RE_0LF1RG_1RB0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15711_09 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LE_1LD1LE_0RF0LG_1LB0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RE_1RD1RE_0LF0RG_1RB0RA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15711_10 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1LE_1LD1LE_0RF1LG_1LB0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1RE_1RD1RE_0LF1RG_1RB0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15711_11 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RE_1LB1LG_1LA0RC_1RE---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LE_1RB1RG_1RA0LC_1LE---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15711_12 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1LE_0LA0RB_0RF---_1LD1RG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15711_13 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1LE_0LA0RB_0RF---_1RD1RG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15711_14 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0LF1RF_1LD1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

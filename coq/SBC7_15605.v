(* SBC7_15605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LE_1LG0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RE_1RG0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LE_1LG0LG_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RE_1RG0RG_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LE_1LG0LG_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RE_1RG0RG_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LE_1LG0LG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RE_1RG0RG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LE_1RG0LG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RE_1LG0RG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LE_1RG0RG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RE_1LG0LG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15605_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LG_0LF1LA_0RA0RD_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RG_0RF1RA_0LA0LD_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LG_0LF1LA_0RA1LD_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RG_0RF1RA_0LA1RD_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LG_0LF1LA_0RA1LD_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RG_0RF1RA_0LA1RD_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LG_0LF1LA_0RA1LD_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RG_0RF1RA_0LA1RD_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LG_1RB0LF_0RB1LD_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RG_1LB0RF_0LB1RD_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LG_1RB1LF_1RB1LD_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RG_1LB1RF_1LB1RD_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0RF_1RB1LA_0LG1LF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0LF_1LB1RA_0RG1RF_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0RF_1RB1LE_0LG1LF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0LF_1LB1RE_0RG1RF_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15605_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0RE0LF_1RB1LA_1LD1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0LE0RF_1LB1RA_1RD1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

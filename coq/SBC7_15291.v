(* SBC7_15291.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15291) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_1RC1LF_0LG1LF_0LB0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_1LC1RF_0RG1RF_0RB0RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_1RC1LF_1LG1LF_0LB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_1LC1RF_1RG1RF_0RB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15291_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE1LD_1LC0LF_1RB0LB_0LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE1RD_1RC0RF_1LB0RB_0RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE1LD_1LE---_0RA0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE1RD_1RE---_0LA0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE1LD_1LE0RE_0LF0LC_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE1RD_1RE0LE_0RF0RC_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE1LD_1LE0RE_0LF0LC_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE1RD_1RE0LE_0RF0RC_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE1LD_1LE0RE_0LF0LC_1LG0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE1RD_1RE0LE_0RF0RC_1RG0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE1LD_1LE0RE_0LF0LC_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE1RD_1RE0LE_0RF0RC_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15291_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF0LD_1LE0RA_1LB0LG_1LA---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF0RD_1RE0LA_1RB0RG_1RA---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF0LD_1RE---_1LF0LF_0RA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF0RD_1LE---_1RF0RF_0LA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF0LD_1RE---_1LF0LF_0RB1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF0RD_1LE---_1RF0RF_0LB1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15291_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF0LD_1RE1LF_1LD0LB_1LE1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF0RD_1LE1RF_1RD0RB_1RE1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1LE---_0LB0LG_0RA1LE_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1RE---_0RB0RG_0LA1RE_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1LE---_0LB0LG_0RB1LE_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1RE---_0RB0RG_0LB1RE_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15291_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1LE---_0LC0LF_0RG0RE_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1RE---_0RC0RF_0LG0LE_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

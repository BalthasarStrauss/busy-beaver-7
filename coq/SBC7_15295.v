(* SBC7_15295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1RC1LE_0LB0LG_0RB---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1LC1RE_0RB0RG_0LB---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1RC1LE_0LB0LG_1LA---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1LC1RE_0RB0RG_1RA---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1RC1LE_0LB0LG_1RA---_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1LC1RE_0RB0RG_1LA---_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1RC1LE_0LB0LG_1RA---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1LC1RE_0RB0RG_1LA---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1RC1LE_0LB0LG_1RB---_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1LC1RE_0RB0RG_1LB---_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1RC1LE_0LB0LG_1RB---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1LC1RE_0RB0RG_1LB---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF1LD_1RC1LE_0LB0LG_1RB---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF1RD_1LC1RE_0RB0RG_1LB---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15295_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG0LD_1LE0RG_0LF0LF_0LC1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG0RD_1RE0LG_0RF0RF_0RC1LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15295_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG0LD_1LE0RG_1RB0LF_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG0RD_1RE0LG_1LB0RF_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_0LF0LD_0RB0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_0RF0RD_0LB0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_0LF0LD_0RB0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_0RF0RD_0LB0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_0RA0LD_0LB0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_0LA0RD_0RB0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15295_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

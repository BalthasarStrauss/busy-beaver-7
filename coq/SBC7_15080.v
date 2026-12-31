(* SBC7_15080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15080_00 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_0LG1LE_1LF0RD_0LC0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_0RG1RE_1RF0LD_0RC0RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15080_01 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_0LG1LE_1LF1LA_0LC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15080_02 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_0LG1LE_1LF1LA_0LC0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15080_03 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_0LG1LE_1LF1LA_0LC0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15080_04 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_0LG1LE_1LF1LA_0LC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15080_05 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_1LG1LE_1LF1LA_0LC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_1RG1RE_1RF1RA_0RC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15080_06 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_1LG1LE_1LF1LA_0LC0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_1RG1RE_1RF1RA_0RC0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15080_07 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_1LG1LE_1LF1LA_0LC0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_1RG1RE_1RF1RA_0RC0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10010 d1=10110 d1a=101 *)
Lemma sbc7_15080_08 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD0RE_0LB0LC_1RA1LD_1RG0LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;1] [0] [1;0;0;1;0] [1;0;1;1;0] [0;1;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15080_09 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LA_1LE0RB_1LF1LG_1RA0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RA_1RE0LB_1RF1RG_1LA0RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15080_10 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_0LE0RB_1RA0LF_1RG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_0RE0LB_1LA0RF_1LG0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15080_11 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_1RB0RB_1RA0LF_1RG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_1LB0LB_1LA0RF_1LG0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15080_12 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_1RB1LD_1RA0LF_1RG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_1LB1RD_1LA0RF_1LG0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_15080_13 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB---_0LF1LE_0RA1RG_1LG0LB_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=1 *)
Lemma sbc7_15080_14 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB---_0LF1LE_0RA1RG_1LG0LB_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

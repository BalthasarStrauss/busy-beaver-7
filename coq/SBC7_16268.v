(* SBC7_16268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16268_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA1LF_1RB0LD_0LB0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RA1RF_1LB0RD_0RB0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16268_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE0LA_1RB1LF_0LB0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE0RA_1LB1RF_0RB0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16268_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE0LA_1RB1LF_0LB0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE0RA_1LB1RF_0RB0RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE0LB_1RB0LF_1LD0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE0RB_1LB0RF_1RD0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE0LB_1RB0LF_1LD0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE0RB_1LB0RF_1RD0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16268_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA1LD_1LA---_1RB0LF_1LA1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA1RD_1RA---_1LB0RF_1RA1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16268_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA1LD_1LE---_1RB0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA1RD_1RE---_1LB0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16268_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA1RD_0RF0LA_0LC0LD_0LC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16268_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RB1LD_1LA---_1RB0LF_1LA1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LB1RD_1RA---_1LB0RF_1RA1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

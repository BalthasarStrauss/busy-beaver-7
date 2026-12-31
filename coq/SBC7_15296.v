(* SBC7_15296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_1RB0LD_0LB0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_1LB0RD_0RB0LE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_0RE---_1LF0LF_1LG1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_0LE---_1RF0RF_1RG1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1RE---_1LF0LF_0LB1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1LE---_1RF0RF_0RB1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1RE---_1LF0LF_0LC1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1LE---_1RF0RF_0RC1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1RE---_1LF0LF_0RA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1LE---_1RF0RF_0LA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1RE---_1LF0LF_0RC1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1LE---_1RF0RF_0LC1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1RE---_1LF0LF_1LA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1LE---_1RF0RF_1RA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1RE---_1LF0LF_1LG1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1LE---_1RF0RF_1RG1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1RE---_1LF0LF_1RA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1LE---_1RF0RF_1LA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1RE---_1LF0LF_1RB1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1LE---_1RF0RF_1LB1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE---_0LB0LF_0RG1LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE---_0RB0RF_0LG1RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE---_0LB0LF_1LE0LG_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE---_0RB0RF_1RE0RG_0LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE---_0LB0LF_1LE0LG_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE---_0RB0RF_1RE0RG_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15296_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE---_0LB0LF_1LE1LG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE---_0RB0RF_1RE1RG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

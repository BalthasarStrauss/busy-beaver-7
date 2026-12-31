(* SBC7_15272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15272_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE1LG_1LC0LF_0LC1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE1RG_1RC0RF_0RC1LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_0LB1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_0RB1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_0LC1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_0RC1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_0RA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_0LA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_0RB1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_0LB1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_0RC1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_0LC1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_0RF1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_0LF1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_1LA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_1RA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_1LC1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_1RC1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_1LG1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_1RG1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_1RA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_1LA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1RE---_1LF0LF_1RB1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1LE---_1RF0RF_1LB1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA1LD_1LE---_0LB0LF_0RG0LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA1RD_1RE---_0RB0RF_0LG0RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA1LD_1LE---_0LB0LF_0RG0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA1RD_1RE---_0RB0RF_0LG0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15272_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA1LD_1LE---_0LB0LF_0RG1LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA1RD_1RE---_0RB0RF_0LG1RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

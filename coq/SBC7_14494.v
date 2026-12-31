(* SBC7_14494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14494_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG1LD_1RE---_1LB0LF_0LG1LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RG1RD_1LE---_1RB0RF_0RG1RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14494_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE---_1LF0LG_1LB0RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE---_1RF0RG_1RB0LG_0RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14494_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE0RA_1LC0LF_0LG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE0LA_1RC0RF_0RG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE0RA_1LC0LF_0LG---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE0LA_1RC0RF_0RG---_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE0RC_1LC0LF_0LG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE0LC_1RC0RF_0RG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE1LB_0RD0LF_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE1RB_0LD0RF_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1RE1LF_0LD0LD_1LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1LE1RF_0RD0RD_1RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1RE1LF_0LD0RG_1LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1LE1RF_0RD0LG_1RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_14494_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0LG_1LF0LG_1LB0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE0RG_1RF0RG_1RB0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E D [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0RC_1LC0LF_0LG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE0LC_1RC0RF_0RG---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0RC_1LC0LF_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE0LC_1RC0RF_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0RF_0RF0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE0LF_0LF0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14494_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0RF_0RF0LG_0RB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE0LF_0LF0RG_0LB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0RF_0RF0LG_1RF1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE0LF_0LF0RG_1LF1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14494_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0RG_1LC0LF_0LC---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE0LG_1RC0RF_0RC---_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

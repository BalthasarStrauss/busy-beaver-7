(* SBC7_15629.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15629) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LF0LD_1LE---_1RB0RA_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0RF0RD_1RE---_1LB0LA_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15629_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LF0LD_1LE---_1RE0RA_0LG0RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0RF0RD_1RE---_1LE0LA_0RG0LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LF0LD_1LE---_1RF0LF_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0RF0RD_1RE---_1LF0RF_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LF0LD_1LE---_1RF0LF_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0RF0RD_1RE---_1LF0RF_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_04 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LF0LD_1LE---_1RF0RA_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0RF0RD_1RE---_1LF0LA_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_05 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LF0LD_1LE---_1RF0RA_0LG0RA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0RF0RD_1RE---_1LF0LA_0RG0LA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_06 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_1LE---_1RF0LG_1LD0RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF0RD_1RE---_1LF0RG_1RD0LA_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15629_07 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15629_08 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1RC1LE_0LB0LG_---1LA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1LC1RE_0RB0RG_---1RA_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_09 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RD_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_10 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15629_11 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_0RE---_1LF0LF_1LG1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_0LE---_1RF0RF_1RG1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15629_12 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0RA_1LC0LF_0LG1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0LA_1RC0RF_0RG1LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15629_13 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1RE---_1LF0LF_0LB1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1LE---_1RF0RF_0RB1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15629_14 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1RE---_1LF0LF_0RA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1LE---_1RF0RF_0LA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

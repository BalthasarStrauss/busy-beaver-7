(* SBC7_19366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19366_00 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_0LA0LF_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_0RA0RF_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F D [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_01 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_0LF0LF_1LG1LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_0RF0RF_1RG1RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_02 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_1RB0LF_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_1LB0RF_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_03 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_1RB0LF_1LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_1LB0RF_1RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_04 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_1RB0LF_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_1LB0RF_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_05 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LD_1RB0LF_1LG1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RD_1LB0RF_1RG1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_06 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LA0LF_0RC1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RA0RF_0LC1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_07 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LA0LF_0RE1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RA0RF_0LE1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_08 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LA0LF_0RF1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RA0RF_0LF1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19366_09 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LA0LF_1LB1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RA0RF_1RB1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_10 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LA0LF_1LD1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RA0RF_1RD1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_11 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LA0LF_1RE1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RA0RF_1LE1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_12 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_0LA0LF_1RF1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_0RA0RF_1LF1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_13 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_1RB0LF_1LB1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_1LB0RF_1RB1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19366_14 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_1RB0LF_1RA1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_1LB0RF_1LA1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

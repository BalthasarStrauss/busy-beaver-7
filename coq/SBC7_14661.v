(* SBC7_14661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_1LC1LB_0LG1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_1RC1RB_0RG1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_1LC1LE_0LB1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_1RC1RE_0RB1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_1LC1LG_0LB1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_1RC1RG_0RB1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_14661_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_1LC1LG_0LE1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_1RC1RG_0RE1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_1LC1LG_0LG1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_1RC1RG_0RG1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1RF_1LC0LG_0LE1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1LF_1RC0RG_0RE1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1RF_1LC1LG_0LE1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1LF_1RC1RG_0RE1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14661_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE---_0LF0LF_0LC0RC_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE---_0RF0RF_0RC0LC_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14661_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LA_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14661_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RC_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LC_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14661_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14661_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE0RA_0RE1LF_1LC---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE0LA_0LE1RF_1RC---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_13 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE0RA_0RE1LF_1LC---_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE0LA_0LE1RF_1RC---_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14661_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_1LE1LB_0RE1LF_0RD---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_1RE1RB_0LE1RF_0LD---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

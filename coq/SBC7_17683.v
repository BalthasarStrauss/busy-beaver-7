(* SBC7_17683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LD_1LE0RC_1LF0LG_1RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RD_1RE0LC_1RF0RG_1LA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE1LB_1LC0LG_1RA1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF0RD_1RE1RB_1RC0RG_1LA1LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1LF0LF_0LC1LF_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1RF0RF_0RC1RF_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_1LF0LG_1LD1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_1RF0RG_1RD1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1LG1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1RG1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1RE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1LE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RB_0LB0LG_0RA1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LB_0RB0RG_0LA1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RE_0LB0LG_0RB---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LE_0RB0RG_0LB---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE0RG_1LC0LF_1LD---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE0LG_1RC0RF_1RD---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17683_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LB_1LC1RF_0LC1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RB_1RC1LF_0RC1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17683_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LB_0RD0LG_1LD0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RB_0LD0RG_1RD0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17683_13 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_0LC---_1LF0LA_1RE0RG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RE0RD_0RC---_1RF0RA_1LE0LG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17683_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_0LC---_1LF0LA_1RE0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RE0RD_0RC---_1RF0RA_1LE0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

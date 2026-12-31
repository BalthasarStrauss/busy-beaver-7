(* SBC7_17871.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17871) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17871_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_0LE0LF_1RA---_1LB0LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_0RE0RF_1LA---_1RB0RG_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17871_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_1LE0LF_1RB0RG_0LE0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_1RE0RF_1LB0LG_0RE0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17871_02 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD0LD_0LE1LF_1RF0LB_1LA---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD0RD_0RE1RF_1LF0RB_1RA---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17871_03 : ~halts (TM_from_str "1RB0RB_1RC---_1LD1RF_1LE0LD_1RC1LG_0RE0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD1LF_1RE0RD_1LC1RG_0LE0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17871_04 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0RA_1LD0LB_1LF1RD_1LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD0LA_1RD0RB_1RF1LD_1RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17871_05 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RA_1LE0LD_1LA0LG_0LC1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LA_1RE0RD_1RA0RG_0RC1LB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17871_06 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RF_1RG0LE_1LB0RE_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LF_1LG0RE_1RB0LE_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17871_07 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD0LE_1RA1LE_0LF0RD_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD0RE_1LA1RE_0RF0LD_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17871_08 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1LB_0LB1RG_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1RB_0RB1LG_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17871_09 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RF_0LE0LD_1LB1LF_0RB0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD1LF_0RE0RD_1RB1RF_0LB0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17871_10 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17871_11 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_0LA0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_0RA0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17871_12 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_0RG0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_0LG0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17871_13 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_0RG0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_0LG0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17871_14 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1LA0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1RA0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

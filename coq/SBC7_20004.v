(* SBC7_20004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC1LD_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC1RD_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC1LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC1RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20004_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LE_1LF1LG_1RB0LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RE_1RF1RG_1LB0RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20004_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LF_0RD1LB_1LG0LG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RF_0LD1RB_1RG0RG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20004_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LG_1LF1LB_1RE0LD_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RG_1RF1RB_1LE0RD_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_0RA0LF_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_0LA0RF_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LA0LF_0LC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RA0RF_0RC0LG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LA0LF_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RA0RF_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LA0LF_0LG1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RA0RF_0RG1RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LA0LF_1LG0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RA0RF_1RG0RC_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LF0LG_0RA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RF0RG_0LA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LF0LG_0RB---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RF0RG_0LB---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LF0LG_0RB---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RF0RG_0LB---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LF0LG_0RB---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RF0RG_0LB---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20004_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1LF0LG_1RB---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1RF0RG_1LB---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

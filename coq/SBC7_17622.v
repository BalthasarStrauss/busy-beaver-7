(* SBC7_17622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17622_00 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LC_1RG1LF_0LA0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RC_1LG1RF_0RA0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17622_01 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_0LG1LF_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_0RG1RF_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17622_02 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1LG1LF_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1RG1RF_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17622_03 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17622_04 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RE0LD_1LB0LG_0LC1RF_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LE0RD_1RB0RG_0RC1LF_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17622_05 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB0LG_0RA1RA_0LC0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB0RG_0LA1LA_0RC0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17622_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB0LG_0RA1RB_0LC0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB0RG_0LA1LB_0RC0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17622_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LF_1LE1RA_0LC1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RF_1RE1LA_0RC1LG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17622_08 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LG_0RA1RA_0LC0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RG_0LA1LA_0RC0LF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17622_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_1RF1LF_0RA0LA_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB---_1LF1RF_0LA0RA_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17622_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_1RF1LF_0RA0LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB---_1LF1RF_0LA0RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17622_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17622_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE1LG_1RB0LF_1LD0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE1RG_1LB0RF_1RD0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17622_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RA0LF_0LC1LG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LA0RF_0RC1RG_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17622_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RG_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

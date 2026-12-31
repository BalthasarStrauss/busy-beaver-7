(* SBC7_14208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14208_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LC1LG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RC1RG_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14208_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1RB0LC_1LG0RB_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1LB0RC_1RG0LB_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14208_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1RB0LC_1LG1LB_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1LB0RC_1RG1RB_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14208_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA---_1RG1RB_1LG1LG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA---_1LG1LB_1RG1RG_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14208_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_1LB1RB_1LD1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_1RB1LB_1RD1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A D [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14208_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_0LC1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_0RC1LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14208_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RA_1LD1RB_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LA_1RD1LB_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14208_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RB_1LD1RB_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LB_1RD1LB_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14208_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RE_1LD1RB_0LC0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LE_1RD1LB_0RC0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14208_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RE_1LD1RB_0LC1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LE_1RD1LB_0RC1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14208_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LG_1LD1RB_1LD0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RG_1RD1LB_1RD0RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14208_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RE_1RB0LC_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LE_1LB0RC_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14208_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RE_1RB0LC_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LE_1LB0RC_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14208_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_0RA0LE_1LD0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_0LA0RE_1RD0RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14208_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RG_0RA0LE_1LD0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1LG_0LA0RE_1RD0LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

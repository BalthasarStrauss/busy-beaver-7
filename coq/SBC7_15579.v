(* SBC7_15579.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15579) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_00 : ~halts (TM_from_str "1RB1LC_0RC1RC_0LD0RE_1RE0LE_0RF1LG_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_01 : ~halts (TM_from_str "1RB1LC_0RC1RC_0LD1LD_0RE0LF_1LF1RB_0LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_0RD1RD_0LE0RF_1RF1LB_0RA0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_02 : ~halts (TM_from_str "1RB1LC_0RC1RC_0LD1LG_0RE0LF_1LD1LF_0LA0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_0RD1RG_0LE0RF_1RD1RF_0RA0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_03 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA0RE_0RA0LF_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA0LE_0LA0RF_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_04 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA0RF_0RA---_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA0LF_0LA---_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_05 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA0RF_0RF---_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA0LF_0LF---_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_06 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LA1RF_0RA---_1LF0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RA1LF_0LA---_1RF0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_07 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0LE_0RF0LG_1RB0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0RE_0LF0RG_1LB0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_08 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0LF_0RF0LG_0RA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0RF_0LF0RG_0LA0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_09 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0LG_0RF0LE_0LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0RG_0LF0RE_0RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_10 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RB_0RF0LG_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LB_0LF0RG_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_11 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RB_0RF0LG_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LB_0LF0RG_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_12 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RF_1RF---_0RD0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LF_1LF---_0LD0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_13 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RF_1RF---_1LB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LF_1LF---_1RB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15579_14 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD1LE_0LA0RG_0RF---_0LD1RB_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD1RE_0RA0LG_0LF---_0RD1LB_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7_19487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_00 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RD_0LA0LE_0RF0LD_1RB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LD_0RA0RE_0LF0RD_1LB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_01 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RD_0LA0LE_0RF0LD_1RB1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LD_0RA0RE_0LF0RD_1LB1LC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_02 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RD_0LA0LE_0RF0LF_1RB0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LD_0RA0RE_0LF0RF_1LB0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_03 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RD_0LA0LE_0RF0LG_1RB0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LD_0RA0RE_0LF0RG_1LB0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_04 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RD_0LA0LE_0RF1LE_1RB0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LD_0RA0RE_0LF1RE_1LB0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_05 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RD_0LA1LE_0RF0LE_0LD1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LD_0RA1RE_0LF0RE_0RD1LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_06 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RD_0LA1LE_0RF0LE_0LD1RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LD_0RA1RE_0LF0RE_0RD1LB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_07 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA0LF_0LA0LF_0RA0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA0RF_0RA0RF_0LA0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_08 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA0LF_0LA0LF_0RA0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA0RF_0RA0RF_0LA0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_09 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA0LF_0LA0LF_0RA0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA0RF_0RA0RF_0LA0RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_10 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA0LF_0LA0LF_0RA0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA0RF_0RA0RF_0LA0RE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_11 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LA_0LA0LF_0RA0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RA_0RA0RF_0LA0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_12 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA0RD_0RB---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA0LD_0LB---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_13 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA0RD_0RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA0LD_0LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19487_14 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA0RD_0RB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA0LD_0LB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

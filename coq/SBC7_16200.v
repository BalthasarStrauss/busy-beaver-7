(* SBC7_16200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16200_00 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1LC_0LA1RG_0LF0RG_0RB0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1RC_0RA1LG_0RF0LG_0LB0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16200_01 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1LG_0LA---_0LF0LG_0RC0LD_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1RG_0RA---_0RF0RG_0LC0RD_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16200_02 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RA_0RA1RE_0LA0RF_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16200_03 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RA_0RB1RE_0LA0RF_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16200_04 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA---_0RF0RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16200_05 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RG_0RC0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA---_0RF0LG_0LC0RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16200_06 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RG_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA---_0RF0LG_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16200_07 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_1LF0LG_0LA1RC_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA---_1RF0RG_0RA1LC_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16200_08 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_1LF0LG_0LA1RC_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA---_1RF0RG_0RA1LC_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16200_09 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA0LD_0LF0RC_0RC0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA0RD_0RF0LC_0LC0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16200_10 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA0RF_1LF0RC_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA0LF_1RF0LC_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16200_11 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA0RG_1LF0LC_0LC0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA0LG_1RF0RC_0RC0RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16200_12 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA0RG_1LF0LC_1RA0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA0LG_1RF0RC_1LA0RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16200_13 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA0RG_1LF0LC_1RB0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA0LG_1RF0RC_1LB0RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16200_14 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA1LG_0LF0RD_0RC0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA1RG_0RF0LD_0LC0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

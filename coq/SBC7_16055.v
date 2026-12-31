(* SBC7_16055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16055) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16055_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_1LF0RC_1RB0LD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_1RF0LC_1LB0RD_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16055_01 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_1RA1RE_1LF0RB_1RC1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16055_03 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16055_04 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16055_05 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_1LF0RA_1LC0RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_1RF0LA_1RC0LG_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_06 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA0LD_1LF0RG_1LC1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA0RD_1RF0LG_1RC1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA0LG_1LF0RA_1LC0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA0RG_1RF0LA_1RC0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_08 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA0LG_1LF0RA_1LC1RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA0RG_1RF0LA_1RC1LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA0RA_0LF0RG_1LC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA0LA_0RF0LG_1RC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA0RB_0LF0RG_1LC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA0LB_0RF0LG_1RC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_11 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_1RA---_0LF0RA_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_1LA---_0RF0LA_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_12 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0LG_1LC0LD_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0RG_1RC0RD_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_13 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16055_14 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

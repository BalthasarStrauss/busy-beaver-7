(* SBC7_15488.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15488) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_00 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA0RB_1RC1RB_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA0LB_1LC1LB_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15488_01 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA0RG_0RE1LA_0LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA0LG_0LE1RA_0RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_02 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA0RG_0RF---_0LD0RD_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA0LG_0LF---_0RD0LD_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15488_03 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA0RG_1RC1RB_0LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA0LG_1LC1LB_0RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_04 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RB_0RB---_0RG0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LB_0LB---_0LG0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_05 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RB_0RB---_0RG0LD_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LB_0LB---_0LG0RD_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_06 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RB_0RB---_0RG1LF_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LB_0LB---_0LG1RF_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_07 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RB_1RF---_0LD0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LB_1LF---_0RD0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_08 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RB_1RF---_0LD0LG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LB_1LF---_0RD0RG_0LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_09 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RB_1RF---_0RD0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LB_1LF---_0LD0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_10 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RD_1RB0RB_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LD_1LB0LB_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_11 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RD_1RB0RB_0LG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LD_1LB0LB_0RG0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_12 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RE_0RF0LB_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LE_0LF0RB_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15488_13 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RF_1RB1LG_0LE0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LF_1LB1RG_0RE0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15488_14 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA1RG_0RF---_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA1LG_0LF---_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

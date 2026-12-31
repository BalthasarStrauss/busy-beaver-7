(* SBC7_15554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_00 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0LA0RF_---0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0RA0LF_---0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_01 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0LD1LF_0RF0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0RD1RF_0LF0LC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_02 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0LG0LF_1RE---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0RG0RF_1LE---_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_03 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0LG0RF_---0RG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0RG0LF_---0LG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_04 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1LE_0RG0LF_0RB0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1RE_0LG0RF_0LB0RD_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_05 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RC_---0LF_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LC_---0RF_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_06 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RC_0LD0LF_0RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LC_0RD0RF_0LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_07 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RC_0LF0RB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LC_0RF0LB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_08 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RD_---0LF_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LD_---0RF_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_09 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RD_0RC0LF_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LD_0LC0RF_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_10 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RE_0LF0RB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LE_0RF0LB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_11 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RE_0LG0LF_0RG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LE_0RG0RF_0LG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_12 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RE_0RG0LF_0RE0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LE_0LG0RF_0LE0RD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_13 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RF_0LA0RE_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LF_0RA0LE_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15554_14 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RG_---0LF_0RB0LD_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LG_---0RF_0LB0RD_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

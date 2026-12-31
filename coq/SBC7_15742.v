(* SBC7_15742.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15742) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_00 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_01 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_02 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_03 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_04 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_05 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_0LG0LF_1LE0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_0RG0RF_1RE0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_06 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_0LG0LF_1LE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_0RG0RF_1RE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_07 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_0LG0LF_1LE0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_0RG0RF_1RE0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_08 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_0LG0LF_1LE0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_0RG0RF_1RE0RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_09 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_0LG0LF_1LE0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_0RG0RF_1RE0RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_0LG0LF_1LE0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_0RG0RF_1RE0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_11 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_0LG0LF_1LE0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_0RG0RF_1RE0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_12 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_0RF0LF_1LE1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_0LF0RF_1RE1LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15742_13 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_1LG0LF_1LE0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_1RG0RF_1RE0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15742_14 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE0LG_0LF0RD_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE0RG_0RF0LD_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

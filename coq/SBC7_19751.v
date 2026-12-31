(* SBC7_19751.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19751) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19751_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD0LA_1LE0LA_1LF0LD_0LB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD0RA_1RE0RA_1RF0RD_0RB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19751_01 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD1LD_1LA1RB_0LF0LA_0LA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD1RD_1RA1LB_0RF0RA_0RA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19751_02 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD1LD_1LA1RB_0LF0LA_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD1RD_1RA1LB_0RF0RA_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19751_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD1LD_1LA1RB_0LF0LA_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD1RD_1RA1LB_0RF0RA_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19751_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RF_0RE0LD_1LF0LG_0LC1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA0LF_0LE0RD_1RF0RG_0RC1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19751_05 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19751_06 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19751_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19751_08 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19751_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19751_10 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19751_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19751_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19751_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19751_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LG_0RA1LF_0LD---_1LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RG_0LA1RF_0RD---_1RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F B [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

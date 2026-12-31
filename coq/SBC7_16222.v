(* SBC7_16222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16222_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LB_0LA0RD_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RB_0RA0LD_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16222_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LB_0LA0RD_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RB_0RA0LD_0LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16222_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LD_0LA1LB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RD_0RA1RB_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16222_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LF_0LA1LB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RF_0RA1RB_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16222_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LB_1LD0RC_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RB_1RD0LC_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16222_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LB_1LD0RC_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RB_1RD0LC_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16222_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LB_1LD0RF_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RB_1RD0LF_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16222_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LB_1LD0RF_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RB_1RD0LF_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16222_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LB_1LD1LB_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RB_1RD1RB_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16222_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LB_1LD1LB_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RB_1RD1RB_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16222_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LD_0LB0RC_0LA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RD_0RB0LC_0RA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16222_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LD_0LB0RC_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RD_0RB0LC_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16222_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LD_0LB0RC_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RD_0RB0LC_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16222_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LD_0LB0RC_0LG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RD_0RB0LC_0RG1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16222_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA0LD_0LB0RF_0LG0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA0RD_0RB0LF_0RG0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7_15427.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15427) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15427_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LB_0LG1RF_0RC1LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RB_0RG1LF_0LC1RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15427_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LB_0RF0RD_0LD1LG_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RB_0LF0LD_0RD1RG_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LD_0LA0RF_0RG0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RD_0RA0LF_0LG0RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LD_0LA0RF_0RG0LB_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RD_0RA0LF_0LG0RB_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15427_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LD_0LA0RF_0RG0LB_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RD_0RA0LF_0LG0RB_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG0LB_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG0RB_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1LD_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1RD_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1LF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1RF_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15427_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0RF_0LG1RF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0LF_0RG1LF_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

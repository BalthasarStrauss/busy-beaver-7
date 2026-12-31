(* SBC7_16498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_00 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1RB_0LA1LD_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1LB_0RA1RD_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_01 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE1LD_1LF0LF_0LA0RF_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE1RD_1RF0RF_0RA0LF_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_02 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE1LD_1LF0LF_0LA1LB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE1RD_1RF0RF_0RA1RB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_03 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE1LD_1LF0LF_0LA1LB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE1RD_1RF0RF_0RA1RB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16498_04 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RG_0RE0LE_1LF0LB_0LA0RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LG_0LE0RE_1RF0RB_0RA0LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_05 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA0RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA0LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_06 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1LB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1RB_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_07 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1LB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1RB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_08 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1LD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1RD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_09 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1LD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1RD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_10 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16498_11 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_12 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16498_13 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1RD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16498_14 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LE_0RE0LF_1LF0RF_0LA1RD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RE_0LE0RF_1RF0LF_0RA1LD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

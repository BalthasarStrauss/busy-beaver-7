(* SBC7_15877.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15877) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1LG_0RC0LD_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1RG_0LC0RD_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1LG_0RC0LD_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1RG_0LC0RD_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1LG_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1RG_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15877_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1RG_0RC0LD_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1LG_0LC0RD_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1RG_0RC0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1LG_0LC0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15877_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1RG_0RC0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1LG_0LC0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15877_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1RG_0RG0LD_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1LG_0LG0RD_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0RF0LE_0LG1LF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0LF0RE_0RG1RF_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0RF0RD_0LG1LF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0LF0LD_0RG1RF_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0RF1LB_0LG1LF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0LF1RB_0RG1RF_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_1LF0LB_0LA1RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_1RF0RB_0RA1LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_1LF0LG_0LA1RE_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_1RF0RG_0RA1LE_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_1LF0LG_0LA1RF_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_1RF0RG_0RA1LF_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_1LF1LB_0LA0RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_1RF1RB_0RA0LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15877_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_1LF1LB_0LA1RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_1RF1RB_0RA1LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

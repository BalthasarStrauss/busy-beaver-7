(* SBC7_15893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RB_0LF1LB_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LB_0RF1RB_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RB_0LF1LD_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LB_0RF1RD_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RB_0LF1LF_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LB_0RF1RF_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RB_0LF1LF_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LB_0RF1RF_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RF_0LF0LB_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LF_0RF0RB_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RF_0LF0LB_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LF_0RF0RB_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15893_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_1RE0RF_1RB0LA_1LG1RD_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LG_0LA0RB_0LF0RD_1LC0LD_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RG_0RA0LB_0RF0LD_1RC0RD_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LG_0LA0RB_0LF0RG_1LC0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RG_0RA0LB_0RF0LG_1RC0RD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15893_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LG_0LA0RB_1RA0LF_1LC0LD_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RG_0RA0LB_1LA0RF_1RC0RD_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LG_0LA0RD_0LF0LB_0RC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RG_0RA0LD_0RF0RB_0LC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LG_0LA0RD_0LF0LB_0RC0LD_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RG_0RA0LD_0RF0RB_0LC0RD_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15893_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LG_0LA0RD_0LF0LB_0RC0LD_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RG_0RA0LD_0RF0RB_0LC0RD_1RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15893_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LG_0LA0RD_0LF0LB_0RC0LD_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RG_0RA0LD_0RF0RB_0LC0RD_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15893_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LG_0LA0RD_0LF0LB_0RC0LD_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RG_0RA0LD_0RF0RB_0LC0RD_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

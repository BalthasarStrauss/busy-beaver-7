(* SBC7_15892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA0RD_1RC0LB_0RD0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA0LD_1LC0RB_0LD0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA0RD_1RC1LB_0RD0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA0LD_1LC1RB_0LD0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF0LB_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF0RB_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF0RD_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF0LD_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF0RG_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF0LG_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF1LB_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF1RB_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF1LD_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF1RD_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF1LF_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF1RF_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15892_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_1RC0RD_0RE0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_1LC0LD_0LE0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15892_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LF_0LF0LB_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RF_0RF0RB_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LF_0LF0LB_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RF_0RF0RB_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LF_0LF1LB_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RF_0RF1RB_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RB_0LF0LB_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LB_0RF0RB_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RB_0LF0LB_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LB_0RF0RB_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15892_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1RB_0LF0LB_0RG0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1LB_0RF0RB_0LG0RD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

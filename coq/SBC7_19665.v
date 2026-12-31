(* SBC7_19665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19665_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LC_1LF1LB_0LA0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RC_1RF1RB_0RA0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19665_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LE_1LF1LB_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RE_1RF1RB_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19665_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LE_1LF1LB_0LA0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RE_1RF1RB_0RA0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19665_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LF_1LF1LB_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RF_1RF1RB_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19665_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LG_1LF1LB_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RG_1RF1RB_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19665_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0LG_1LF1LB_0LA0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0RG_1RF1RB_0RA0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19665_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0RC_1LF1LB_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0LC_1RF1RB_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19665_07 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0RC_1LF1LB_0LA0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0LC_1RF1RB_0RA0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19665_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0RE_1LF1LB_0LA0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0LE_1RF1RB_0RA0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19665_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE0RE_1LF1LB_0LA0LF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE0LE_1RF1RB_0RA0RF_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19665_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE1LC_1LF1RD_0LA0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE1RC_1RF1LD_0RA0RF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19665_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0RE1LD_1LF1LB_0LA0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0LE1RD_1RF1RB_0RA0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19665_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LF_0LD0RE_0RF0LB_1LG1LC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RF_0RD0LE_0LF0RB_1RG1RC_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19665_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_0RE0LG_1LF1LB_0LA0RD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LD_0LE0RG_1RF1RB_0RA0LD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_19665_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LF_0LD1RD_0RG0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_0RA0RF_0RD1LD_0LG0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

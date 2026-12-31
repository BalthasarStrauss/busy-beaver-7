(* SBC7_16496.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16496) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_00 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LD1LF_0LA0RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RD1RF_0RA0LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_01 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LD1LF_0LA0RF_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RD1RF_0RA0LF_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_02 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LD1LF_0LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RD1RF_0RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_03 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LD1LF_0LA1LB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RD1RF_0RA1RB_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_04 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LD1LF_0LA1LB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RD1RF_0RA1RB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_05 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LD1LF_0LA1LB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RD1RF_0RA1RB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_06 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LD1LF_0LA1RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RD1RF_0RA1LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_07 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF---_0LA0RF_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF---_0RA0LF_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_08 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF---_0LA1LB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF---_0RA1RB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_09 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0LC_0LA1RE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0RC_0RA1LE_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_10 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0RA_0LA1LB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0LA_0RA1RB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_11 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0RA_0LA1RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0LA_0RA1LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_12 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0RB_0LA1LB_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0LB_0RA1RB_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_13 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0RC_0LA1LB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0LC_0RA1RB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16496_14 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0RC_0LA1RE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0LC_0RA1LE_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

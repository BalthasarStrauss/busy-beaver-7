(* SBC7_16497.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16497) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16497_00 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0RF_0LA1LD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0LF_0RA1RD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16497_01 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0RG_0LA1RE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0LG_0RA1LE_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_02 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LB_0LA1LB_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RB_0RA1RB_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_03 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA0RF_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA0LF_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_04 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1RB_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_05 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1LB_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1RB_0LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_06 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1LB_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1RB_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_07 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1LB_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1RB_0LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_08 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1LB_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1RB_0LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_09 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1LB_0RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1RB_0LE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16497_10 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1RB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1LB_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_11 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1RB_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1LB_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_12 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1LC_0LA1RB_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1RC_0RA1LB_0LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_13 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1RB_0LA1LB_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1LB_0RA1RB_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16497_14 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF1RB_0LA1LD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF1LB_0RA1RD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

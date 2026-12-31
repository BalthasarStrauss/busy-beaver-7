(* SBC7_15528.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15528) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_00 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD0RF_0RE0LF_1LD1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD0LF_0LE0RF_1RD1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD0RF_0RE0LF_1LF0RB_0LA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD0LF_0LE0RF_1RF0LB_0RA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD0RF_0RE0LG_1LF0LB_0LA1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD0LF_0LE0RG_1RF0RB_0RA1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD0RF_1RE0LF_1LE0LA_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD0LF_1LE0RF_1RE0RA_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_04 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD0RG_1RE0LG_0LB---_1LG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD0LG_1LE0RG_0RB---_1RG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LD_0RE0LF_1LF0RF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RD_0LE0RF_1RF0LF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_06 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LD1LF_0LA1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RD1RF_0RA1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LF---_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RF---_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15528_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LF---_0LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RF---_0RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LF0LB_0LA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RF0RB_0RA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LF0LC_0LA1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RF0RC_0RA1LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15528_11 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LF0RF_0LA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RF0LF_0RA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_12 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LF1LB_0LA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RF1RB_0RA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_13 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LF1LB_0LA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RF1RB_0RA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15528_14 : ~halts (TM_from_str "1RB1LC_0RC0RF_0LD1LG_0RE0LF_1LF1LF_0LA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_0RD1RG_0LE0RF_1RF1RF_0RA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

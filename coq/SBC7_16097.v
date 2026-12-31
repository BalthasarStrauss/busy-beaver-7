(* SBC7_16097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16097_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA1LA_0LB1LG_0LA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA1RA_0RB1RG_0RA0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16097_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA1LB_0LB0LG_0LA0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA1RB_0RB0RG_0RA0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16097_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA1LB_0LB1LG_0LA0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA1RB_0RB1RG_0RA0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16097_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA1LB_0LB1LG_0LA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA1RB_0RB1RG_0RA0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16097_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA1LG_1LF0RD_0LB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA1RG_1RF0LD_0RB0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16097_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA1RB_0LB0LG_0LA0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA1LB_0RB0RG_0RA0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16097_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA1RB_0LB1LF_0LA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA1LB_0RB1RF_0RA0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16097_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LC_0LA1RF_0LB0LG_0LA0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RC_0RA1LF_0RB0RG_0RA0LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16097_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LC_0LA1RF_0LB0LG_0LA0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RC_0RA1LF_0RB0RG_0RA0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16097_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LC_0LA1RF_0LB0LG_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RC_0RA1LF_0RB0RG_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16097_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LC_0LA1RF_0LB1LG_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RC_0RA1LF_0RB1RG_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16097_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LC_0LA1RF_0LB1LG_0LA0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RC_0RA1LF_0RB1RG_0RA0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16097_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LC_0RE1RG_0LB1LF_0LA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RC_0LE1LG_0RB1RF_0RA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16097_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LF_0LA0LG_1LD0RD_0RE0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RF_0RA0RG_1RD0LD_0LE0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16097_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LF_0LA0RD_0LB1LD_0RG---_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RF_0RA0LD_0RB1RD_0LG---_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

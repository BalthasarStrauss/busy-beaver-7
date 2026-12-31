(* SBC7_16049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LB_0LD0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RB_0RD0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LB_0RE0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RB_0LE0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16049_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LB_1RE0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RB_1LE0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16049_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LF_0RC0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RF_0LC0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LF_0RC0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RF_0LC0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LG_0LE1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RG_0RE1RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LG_0LE1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RG_0RE1RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LG_0RC1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RG_0LC1RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LG_0RC1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RG_0LC1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LG_0RC1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RG_0LC1LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LG_0RE1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RG_0LE1RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RD_0LB1LG_0RE1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LD_0RB1RG_0LE1RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RE_0LB1LB_0RE0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LE_0RB1RB_0LE0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RE_0LB1RG_---1RD_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LE_0RB1LG_---1LD_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16049_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RF_0LB1LA_0RC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LF_0RB1RA_0LC1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

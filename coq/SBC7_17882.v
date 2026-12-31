(* SBC7_17882.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17882) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_00 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_01 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_02 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_03 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LB_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RB_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_04 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LE_0LG0LD_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RE_0RG0RD_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_05 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LE_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RE_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_06 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LF_0LG0LD_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RF_0RG0RD_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_07 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LF_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RF_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_08 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0LF_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0RF_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_09 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0RC_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0LC_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_10 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0RD_0LG0LD_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0LD_0RG0RD_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_11 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0RD_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0LD_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_12 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0RD_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0LD_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17882_13 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF1RG_0LG0LD_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF1LG_0RG0RD_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17882_14 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF1RG_0LG0LD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF1LG_0RG0RD_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7_14294.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14294) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_00 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LE_1LE0RE_0LB0RB_1LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RE_1RE0LE_0RB0LB_1RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_01 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LE_1LE0RE_0LB0RB_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RE_1RE0LE_0RB0LB_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_02 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LE_1LE0RE_0LB0RC_1LD0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RE_1RE0LE_0RB0LC_1RD0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_03 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LE_1LE0RE_0LB0RC_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RE_1RE0LE_0RB0LC_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14294_04 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LE_1LE0RE_0LB0RE_0RF1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RE_1RE0LE_0RB0LE_0LF1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14294_05 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LE_1LE0RE_0LB1LC_0RD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RE_1RE0LE_0RB1RC_0LD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14294_06 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LE_1LE0RE_0LB1RC_0RF1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RE_1RE0LE_0RB1LC_0LF1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_07 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LG_1LE0RE_0LB0RC_1LD1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RG_1RE0LE_0RB0LC_1RD1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_08 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LG_1LE0RG_0LB---_1LD0LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RG_1RE0LG_0RB---_1RD0RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_09 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RE_1LE0LG_0LB0RC_1LD0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LE_1RE0RG_0RB0LC_1RD0RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14294_10 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RE_1LE1LG_0LB0RC_1LD0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LE_1RE1RG_0RB0LC_1RD0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_11 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RE_1LE1LG_0LB0RG_1LD0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LE_1RE1RG_0RB0LG_1RD0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_12 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RF_1LE1RC_0LB0RE_1LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LF_1RE1LC_0RB0LE_1RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14294_13 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RG_1LE0RE_0LB---_1LB0LE_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LG_1RE0LE_0RB---_1RB0RE_0LG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14294_14 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RG_1LE0RE_0LB0RB_1LB0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LG_1RE0LE_0RB0LB_1RB0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

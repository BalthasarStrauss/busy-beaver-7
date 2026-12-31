(* SBC7_19020.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19020) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19020_00 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LG_1LD1RE_1RA1RF_---0LA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19020_01 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LG_1LE1RE_1RA0RF_---1RA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19020_02 : ~halts (TM_from_str "1RB0RE_1LB0RC_1LF1RD_1RE0LE_0RC0RG_0LD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19020_03 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19020_04 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0RA_1RE0LE_0RF1RG_1LC1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_19020_05 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LB_1RA0LF_0RD0LE_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RB_1LA0RF_0LD0RE_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_19020_06 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LB_1RA0LF_0RD0LE_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RB_1LA0RF_0LD0RE_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_19020_07 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LB_1RA0LF_0RD1RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RB_1LA0RF_0LD1LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_19020_08 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LB_1RA0LF_0RD1RA_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RB_1LA0RF_0LD1LA_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19020_09 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LC_1RA0LF_0RD0LE_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RC_1LA0RF_0LD0RE_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19020_10 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LC_1RA0LF_0RD0LE_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RC_1LA0RF_0LD0RE_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_19020_11 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LF_1RA0LG_0RD0LE_1LB---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RF_1LA0RG_0LD0RE_1RB---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_19020_12 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LF_1RA0LG_0RD1RA_1LB---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RF_1LA0RG_0LD1LA_1RB---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19020_13 : ~halts (TM_from_str "1RB0RE_1LB1RC_1LD1LC_1RA0LF_0RD0LE_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1LC_1RD1RC_1LA0RF_0LD0RE_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19020_14 : ~halts (TM_from_str "1RB0RE_1LB1RC_1LD1LC_1RA0LF_0RD1RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1LC_1RD1RC_1LA0RF_0LD1LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7_17884.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17884) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_00 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF0LG_1RB0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF0RG_1LB0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17884_01 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LA_0LG0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RA_0RG0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_02 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LA_1LG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RA_1RG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_03 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LA_1LG0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RA_1RG0RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17884_04 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LG_0RE0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RG_0LE0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_05 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LG_0RE0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RG_0LE0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_06 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LG_1LB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RG_1RB0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_07 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LG_1LB0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RG_1RB0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17884_08 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LG_1RA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RG_1LA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_09 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LG_1RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RG_1LA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_10 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LG_1RB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RG_1LB0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_11 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_12 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1RG0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1LG0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_13 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1RG0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1LG0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17884_14 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LG_1LB0LD_0RB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RG_1RB0RD_0LB0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

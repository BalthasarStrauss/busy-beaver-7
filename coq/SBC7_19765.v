(* SBC7_19765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19765_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RF1LD_1LA1LG_1RB0LF_1LA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LF1RD_1RA1RG_1LB0RF_1RA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19765_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RG0LD_1LE0LG_1RB0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LG0RD_1RE0RG_1LB0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19765_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RG1LD_1LA1LF_1RB1RD_---0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LG1RD_1RA1RF_1LB1LD_---0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19765_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_1RA---_0RG1LF_0LB0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA1RD_1LA---_0LG1RF_0RB0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19765_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LD_1LA1LG_0LF0LD_0LC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RD_1RA1RG_0RF0RD_0RC1LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19765_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE0LD_1RC---_0RG1LF_0LB0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE0RD_1LC---_0LG1RF_0RB0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19765_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE1LD_1LC0LF_1RB0LB_0LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE1RD_1RC0RF_1LB0RB_0RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19765_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE1LD_1LC0LF_1RB0LB_1LA1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE1RD_1RC0RF_1LB0RB_1RA1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19765_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE1LD_1RA---_0RG1LF_0LB0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE1RD_1LA---_0LG1RF_0RB0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19765_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF0LD_1LE---_0LB0LG_1RF0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF0RD_1RE---_0RB0RG_1LF0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19765_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF0LD_1LE---_0LB0LG_1RG0RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF0RD_1RE---_0RB0RG_1LG0LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19765_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RB1LD_1RA---_1RB1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LB1RD_1LA---_1LB1RF_0RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19765_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RE0LD_0RB---_0LG0LF_0LC1LE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LE0RD_0LB---_0RG0RF_0RC1RE_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19765_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RE0LD_1LE---_0LB0LF_0LC1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LE0RD_1RE---_0RB0RF_0RC1RG_1LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19765_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RE0LD_1LE0RA_1LF0LG_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LE0RD_1RE0LA_1RF0RG_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

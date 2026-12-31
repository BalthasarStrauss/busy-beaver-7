(* SBC7_16267.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16267) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16267_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE0LD_1RC---_1RB1LF_0LB0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE0RD_1LC---_1LB1RF_0RB0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16267_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE1LD_1LA---_1RB0LF_1LA1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE1RD_1RA---_1LB0RF_1RA1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16267_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE1LD_1LE---_1RB0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE1RD_1RE---_1LB0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16267_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE1LD_1RA---_1RB1LF_0LB0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE1RD_1LA---_1LB1RF_0RB0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16267_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE1LD_1RA---_1RB1LF_0LB0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE1RD_1LA---_1LB1RF_0RB0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16267_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1LD_0RB1LE_1RA0LC_1RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1RD_0LB1RE_1LA0RC_1LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16267_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1LD_0RE---_0RB0LC_1RB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1RD_0LE---_0LB0RC_1LB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16267_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1RD_---1LE_0RB0LC_1RB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1LD_---1RE_0LB0RC_1LB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16267_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1RD_---1LE_0RB0LC_1RB0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1LD_---1RE_0LB0RC_1LB0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16267_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1RD_---1LE_0RB0LC_1RG0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1LD_---1RE_0LB0RC_1LG0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16267_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA1LF_1RB0LD_0LB0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RA1RF_1LB0RD_0RB0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16267_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA1LF_1RB0LD_0LB0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RA1RF_1LB0RD_0RB0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16267_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA1LF_1RB0LD_0LB0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RA1RF_1LB0RD_0RB0LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16267_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA1LF_1RB0LD_0LB0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RA1RF_1LB0RD_0RB0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16267_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA1LF_1RB0LD_0LB0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1RA1RF_1LB0RD_0RB0LE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

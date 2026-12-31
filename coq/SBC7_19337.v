(* SBC7_19337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19337_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1LD_1LE---_1LF0RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LB1RD_1RE---_1RF0LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19337_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1LD_1LE0LD_1LF0RD_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LB1RD_1RE0RD_1RF0LD_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19337_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1LD_1LE0RF_1LF1RC_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LB1RD_1RE0LF_1RF1LC_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19337_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1LD_1LE1LB_1LF0RF_1RC0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LB1RD_1RE1RB_1RF0LF_1LC0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19337_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1RD_1LE1LD_1LF0RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LB1LD_1RE1RD_1RF0LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19337_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LB_1LE0LC_1LF0RF_0RA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RB_1RE0RC_1RF0LF_0LA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19337_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LB_1LE0LC_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RB_1RE0RC_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19337_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LB_1LE0LC_1LF1RF_0RA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RB_1RE0RC_1RF1LF_0LA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19337_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LB_1LE0LC_1LF1RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RB_1RE0RC_1RF1LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19337_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LD_1LE0LC_1LF0RF_0RA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RD_1RE0RC_1RF0LF_0LA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19337_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LD_1LE0LC_1LF1RF_0RA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RD_1RE0RC_1RF1LF_0LA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19337_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LD_1LE0LC_1LF1RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RD_1RE0RC_1RF1LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19337_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LD_1LE0RG_1LF0RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RD_1RE0LG_1RF0LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19337_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1LD_1LE1RF_1LF0RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LD1RD_1RE1LF_1RF0LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19337_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RF1LD_1LE---_1LF0RF_0RA0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LF1RD_1RE---_1RF0LF_0LA0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

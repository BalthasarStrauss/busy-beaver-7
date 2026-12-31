(* SBC7_16415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE---_0LB0LG_0RG1LE_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE---_0RB0RG_0LG1RE_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE---_0LB0LG_1RB1LE_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE---_0RB0RG_1LB1RE_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE---_0LC0LG_1RB0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE---_0RC0RG_1LB0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE0LG_0LB1RA_1RB0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE0RG_0RB1LA_1LB0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE1LG_0LB1RA_1RB0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE1RG_0RB1LA_1LB0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16415_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB0LD_1LE1LA_1LA1LC_0LG---_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB0RD_1RE1RA_1RA1RC_0RG---_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE---_0LB0LG_1RB0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE---_0RB0RG_1LB0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE---_0LB0LG_1RB1LE_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE---_0RB0RG_1LB1RE_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE---_0LC0LG_1RB0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE---_0RC0RG_1LB0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE0LF_0LB0LD_0RG1LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE0RF_0RB0RD_0LG1RE_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE0LF_0LB0LD_1RG1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE0RF_0RB0RD_1LG1RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE0LG_0LB0LD_0RF1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE0RG_0RB0RD_0LF1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE0LG_0LB0LD_1RA1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE0RG_0RB0RD_1LA1LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE0LG_0LB0LD_1RB---_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE0RG_0RB0RD_1LB---_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16415_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RB1LD_1LE0LG_0LB0LD_1RF0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LB1RD_1RE0RG_0RB0RD_1LF0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7_18705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE1RG_0LB0LD_1RC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE1LG_0RB0RD_1LC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18705_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LC_0RE0LA_1RG1LA_0RD---_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RC_0LE0RA_1LG1RA_0LD---_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18705_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE---_0LB0LG_0RB0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE---_0RB0RG_0LB0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE---_0LB0LG_0RB1LE_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE---_0RB0RG_0LB1RE_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE0LG_0LB0LD_0RB---_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE0RG_0RB0RD_0LB---_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18705_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE0LG_0LB0LD_0RB0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE0RG_0RB0RD_0LB0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE0LG_0LB0LD_0RG---_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE0RG_0RB0RD_0LG---_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE1LF_0LB0LD_0RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE1RF_0RB0RD_0LG0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE1LF_0LB0LD_0RG0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE1RF_0RB0RD_0LG0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE1LF_0LB0LD_1RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE1RF_0RB0RD_1LG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE1LG_0LB0LD_0RB---_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE1RG_0RB0RD_0LB---_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18705_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE1LG_0LB0LD_0RB0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE1RG_0RB0RD_0LB0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE1LG_0LB0LD_0RB1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE1RG_0RB0RD_0LB1RE_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18705_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE1LG_0LB0LD_0RG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE1RG_0RB0RD_0LG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18705_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE1RG_0LB0LD_0RB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE1LG_0RB0RD_0LB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7_13700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13700_00 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RF_1LA0RF_1RE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LF_1RA0LF_1LE0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13700_01 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE1LD_1LB0RC_1LA0RF_1RE1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE1RD_1RB0LC_1RA0LF_1LE1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13700_02 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LD_1RC1LE_0LB0LF_0RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA1RD_1LC1RE_0RB0RF_0LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13700_03 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LD_1RC1LE_0LB0LF_0RE1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA1RD_1LC1RE_0RB0RF_0LE1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13700_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LD_1RC1LE_0LB0LF_1LC0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA1RD_1LC1RE_0RB0RF_1RC0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13700_05 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LD_1RC1LE_0LB0LF_1LC1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA1RD_1LC1RE_0RB0RF_1RC1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13700_06 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LD_1RC1LE_0LB0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA1RD_1LC1RE_0RB0RF_1RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13700_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LD_1RC1LE_0LB0LF_1LD1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA1RD_1LC1RE_0RB0RF_1RD1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13700_08 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LD_1RC1LE_0LB1LF_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA1RD_1LC1RE_0RB1RF_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13700_09 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD1RC_0RA1LE_---0LF_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD1LC_0LA1RE_---0RF_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13700_10 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD1RC_0RA1LE_---0LF_1LB1LG_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD1LC_0LA1RE_---0RF_1RB1RG_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13700_11 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD1RC_0RA1LE_---1RF_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD1LC_0LA1RE_---1LF_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13700_12 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LA_1RA1LE_1LG0LF_0RE0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0RD1RA_1LA1RE_1RG0RF_0LE0RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13700_13 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LE1LD_0LE0RA_1LF1LG_1RD1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0RE1RD_0RE0LA_1RF1RG_1LD1LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13700_14 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LF0RD_0LF1LE_1LA---_0RA1LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0RF0LD_0RF1RE_1RA---_0LA1RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

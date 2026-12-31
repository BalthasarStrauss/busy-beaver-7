(* SBC7_16599.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16599) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_0RD0LF_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_0LD0RF_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_0RD0LF_0LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_0LD0RF_0RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LA0LF_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RA0RF_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LA0LF_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RA0RF_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LA0LF_0LG0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RA0RF_0RG0RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LC0LF_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RC0RF_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LC0LF_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RC0RF_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16599_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LC0LF_0LG1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RC0RF_0RG1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_0RB---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_0LB---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16599_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RA---_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LA---_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RB---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LB---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16599_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RB---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LB---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16599_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RB---_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LB---_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16599_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RB---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LB---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16599_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

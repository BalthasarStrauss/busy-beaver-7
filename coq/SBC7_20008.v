(* SBC7_20008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LA_0LF0LG_0RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RD_1RE1RA_0RF0RG_0LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LF_1LC0LG_1RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RD_1RE1RF_1RC0RG_1LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LF_1LF0LG_1RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RD_1RE1RF_1RF0RG_1LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_1LE1LF_0RD0LG_1RB---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_1RE1RF_0LD0RG_1LB---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20008_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE1LD_1LB1LF_---1LA_1LG0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE1RD_1RB1RF_---1RA_1RG0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE0LG_1RB0LF_0LC1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE0RG_1LB0RF_0RC1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LC_1RA0LF_0LC1LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RC_1LA0RF_0RC1RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LE_1LA0LF_0LC1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RE_1RA0RF_0RC1RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LE_1LA0LF_0LC1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RE_1RA0RF_0RC1RB_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LE_1LA0LF_0LC1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RE_1RA0RF_0RC1RB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20008_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG1LD_1LE1LF_1RB0LD_0LB0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG1RD_1RE1RF_1LB0RD_0RB0RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20008_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LA1LD_1LE1LF_0LB0LD_0LG0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RA1RD_1RE1RF_0RB0RD_0RG0RE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20008_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LA1LD_1LE1LF_0LB0LD_1LG0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RA1RD_1RE1RF_0RB0RD_1RG0RE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20008_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1LE1LB_1LF0LG_1RA---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RD_1RE1RB_1RF0RG_1LA---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20008_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1LE1LE_1LA0LF_0LG1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RD_1RE1RE_1RA0RF_0RG1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

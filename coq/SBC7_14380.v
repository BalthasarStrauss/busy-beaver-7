(* SBC7_14380.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14380) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14380_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RD1LD_1LE1LF_0LB0LD_1LA0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LD1RD_1RE1RF_0RB0RD_1RA0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14380_01 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RD1RC_1LD1LE_---1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LD1LC_1RD1RE_---1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14380_02 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LE---_1RB0LF_0LC0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RE---_1LB0RF_0RC0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14380_03 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LE---_1RB0LF_0LC0RD_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RE---_1LB0RF_0RC0LD_1RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14380_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LE---_1RB0LF_0LC0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RE---_1LB0RF_0RC0LE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14380_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RG0LD_1LE1LA_1RB0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LG0RD_1RE1RA_1LB0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_14380_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RG0RD_---1RE_0RF0LB_1LG0RC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LG0LD_---1LE_0LF0RB_1RG0LC_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14380_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_1RC1LF_1LA1LF_0LB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0RD_1LC1RF_1RA1RF_0RB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14380_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RB1LD_1LE1LF_0LF0LD_1LG0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LB1RD_1RE1RF_0RF0RD_1RG0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=011011 d1a=011 *)
Lemma sbc7_14380_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RF1LD_0LE0LA_0RF0RC_0LB1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LF1RD_0RE0RA_0LF0LC_0RB1LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C D [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14380_10 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_0RE1LF_1RB0LG_0LE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_0LE1RF_1LB0RG_0RE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14380_11 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LC0LE_1RA1LF_0RB0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1RC0RE_1LA1RF_0LB0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A E [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14380_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LF0LD_1RD1LE_0LA0RB_0RA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RF0RD_1LD1RE_0RA0LB_0LA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14380_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LF0RD_0LA1LE_1RD1LA_0RA1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RF0LD_0RA1RE_1LD1RA_0LA1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14380_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RC0LD_1RE1LF_0RF1LB_0LA1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LC0RD_1LE1RF_0LF1RB_0RA1LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

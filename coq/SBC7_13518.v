(* SBC7_13518.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13518) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_05 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_06 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_07 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_08 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13518_09 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_10 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LG---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_1RG---_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13518_11 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LF0LC_1RB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RF0RC_1LB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13518_12 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LF1LD_1RB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RF1RD_1LB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13518_13 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RE1LF_1LD1RB_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LE1RF_1RD1LB_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13518_14 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RE1LF_1RB1LG_0LE0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LE1RF_1LB1RG_0RE0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

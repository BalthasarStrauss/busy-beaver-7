(* SBC7_13521.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13521) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE1LA_1RB1RA_0RE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE1RA_1LB1LA_0LE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1RD_0LA1LE_1LG1LA_0RA1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1LD_0RA1RE_1RG1RA_0LA1RD_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1RD_1LF1LE_1RD1RB_0RE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1LD_1RF1RE_1LD1LB_0LE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LG0RD_---1LE_1RF1LA_0LA1LE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RG0LD_---1RE_1LF1RA_0RA1RE_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LG1LD_0LE0LF_0RF1LG_1LA---_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RG1RD_0RE0RF_0LF1RG_1RA---_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_05 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LG1LD_0LE0LF_1RF1LG_0RB---_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RG1RD_0RE0RF_1LF1RG_0LB---_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_06 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LG1LD_0LE1LF_0RF1LG_1LA---_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RG1RD_0RE1RF_0LF1RG_1RA---_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_07 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LG1LD_0LE1LF_1RF1LG_0RB---_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RG1RD_0RE1RF_1LF1RG_0LB---_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13521_08 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA0LD_1LE---_1RF0LF_1LG0RB_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA0RD_1RE---_1LF0RF_1RG0LB_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_09 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA0LD_1LE---_1RF0LF_1LG0RB_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA0RD_1RE---_1LF0RF_1RG0LB_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_10 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA0LD_1LE---_1RF0LF_1LG0RB_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA0RD_1RE---_1LF0RF_1RG0LB_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13521_11 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RF0LD_1LE0RC_1LF0LG_1LA1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0LF0RD_1RE0LC_1RF0RG_1RA1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_12 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LE0RD_1LF1LA_0RC0RF_1LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_1RE0LD_1RF1RA_0LC0LF_1RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_13 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LE0RD_1LG1LA_0RC0RF_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_1RE0LD_1RG1RA_0LC0LF_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13521_14 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LE1RD_1LG0RB_0RC1RF_0LA0LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_1RE1LD_1RG0LB_0LC1LF_0RA0RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

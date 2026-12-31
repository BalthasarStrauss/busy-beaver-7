(* SBC7_13520.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13520) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1LG0RB_0RD1LF_0LA---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1RG0LB_0LD1RF_0RA---_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1LG0RB_0RG1LF_0LA---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1RG0LB_0LG1RF_0RA---_1LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1RG1LE_0RA1LF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1LG1RE_0LA1RF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF0LD_0RE1LG_1LA---_0RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF0RD_0LE1RG_1RA---_0LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF0LD_0RE1RC_1LA---_0RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF0RD_0LE1LC_1RA---_0LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13520_05 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF0LD_1LE1LG_1LB1LB_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF0RD_1RE1RG_1RB1RB_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13520_06 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF0LD_1LE1RC_1LB1LB_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF0RD_1RE1LC_1RB1RB_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_07 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF0LD_1RE1LG_0RB---_0RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF0RD_1LE1RG_0LB---_0LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_08 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF0LD_1RE1RC_0RB---_0RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF0RD_1LE1LC_0LB---_0LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_09 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF0RD_---1LE_1RD1LA_0RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF0LD_---1RE_1LD1RA_0LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_10 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LA_1RB1RA_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE0RA_1LB1LA_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_11 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LA_1RB1RA_0RE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE0RA_1LB1LA_0LE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_12 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LE_1RB1RA_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE0RE_1LB1LA_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_13 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LE_1RB1RA_0RE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE0RE_1LB1LA_0LE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13520_14 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE1LA_0RD1RA_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE1RA_0LD1LA_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

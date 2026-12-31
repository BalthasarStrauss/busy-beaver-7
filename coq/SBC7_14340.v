(* SBC7_14340.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14340) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14340_00 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD1RC_1LE0RA_1RG1LF_1LA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_0RD1LC_1RE0LA_1LG1RF_1RA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14340_01 : ~halts (TM_from_str "1RB0LG_0RC0LA_0RD0RB_1LD1LE_0RE1LF_0LA---_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_0LD0LB_1RD1RE_0LE1RF_0RA---_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_02 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0LF_0LE1RA_1RB1LC_0RA---_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0RF_0RE1LA_1LB1RC_0LA---_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_03 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RD_0LE1RB_0LF1LC_0RA1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LD_0RE1LB_0RF1RC_0LA1LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_04 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RD_0LE1RB_0RF1LC_0LA---_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LD_0RE1LB_0LF1RC_0RA---_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_05 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RD_0LE1RB_1LF1LC_0RD1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LD_0RE1LB_1RF1RC_0LD1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14340_06 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RD_0LE1RB_1LF1LC_0RD1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LD_0RE1LB_1RF1RC_0LD1LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_07 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RD_0LE1RB_1LF1LC_1RE1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LD_0RE1LB_1RF1RC_1LE1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_08 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RD_0LE1RB_1RF1LC_0LF1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0RF1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_09 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RD_0LE1RB_1RF1LC_1LF0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_1RF0LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_10 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RF_0LE1RB_0RF1LC_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LF_0RE1LB_0LF1RC_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_11 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RF_0LE1RB_0RF1LC_0LA0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LF_0RE1LB_0LF1RC_0RA0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_12 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RF_0LE1RB_0RF1LC_0LA1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LF_0RE1LB_0LF1RC_0RA1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_13 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RF_0LE1RB_1RB1LC_0LA1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LF_0RE1LB_1LB1RC_0RA1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14340_14 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RG_0LE1RB_1RF1LC_0RC---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LG_0RE1LB_1LF1RC_0LC---_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

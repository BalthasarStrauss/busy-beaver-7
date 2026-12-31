(* SBC7_16406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16406_00 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE0RG_0LA1RC_0RC0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16406_01 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE0RG_1LF1RC_0LC0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16406_02 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE0RG_1LF1RC_0RC0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16406_03 : ~halts (TM_from_str "1RB1LF_1LB0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16406_04 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LA1RD_---0RE_1RB1LA_0LC0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1RA1LD_---0LE_1LB1RA_0RC0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16406_05 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LA1RD_---0RE_1RB1LA_0LC0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1RA1LD_---0LE_1LB1RA_0RC0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16406_06 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LD0LF_0LE0LC_0RA0LG_0RE1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1RD0RF_0RE0RC_0LA0RG_0LE1RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16406_07 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LD0LF_1LE0RE_0RA0LC_1RG---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1RD0RF_1RE0LE_0LA0RC_1LG---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16406_08 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LD0LG_0LE0LC_1LF0RA_1RE---_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1RD0RG_0RE0RC_1RF0LA_1LE---_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16406_09 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LD0LG_1LE0RE_0RA0LC_1RF0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1RD0RG_1RE0LE_0LA0RC_1LF0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16406_10 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LD1LG_0LE0LC_1LF0RA_1RE---_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1RD1RG_0RE0RC_1RF0LA_1LE---_0LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_16406_11 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD1LF_0RG0RE_0LC0LE_0LE0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1LD1RF_0LG0LE_0RC0RE_0RE0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16406_12 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RE0LD_0LA1RC_1LD0RD_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1LC_0LE0RD_0RA1LC_1RD0LD_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16406_13 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RE0LD_1RB1LA_1RD1RG_---0LA_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16406_14 : ~halts (TM_from_str "1RB1LF_1LC---_---1LD_1LE1LG_1RF0LD_1RA0RG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_---1RD_1RE1RG_1LF0RD_1LA0LG_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

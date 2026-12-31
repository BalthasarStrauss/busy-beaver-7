(* SBC7_16427.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16427) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_00 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LA0RD_0LA1LE_1RF---_0LG0RB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RA0LD_0RA1RE_1LF---_0RG0LB_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LA0RD_0RB0LE_1RD0LA_0LG---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RA0LD_0LB0RE_1LD0RA_0RG---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LA0RD_1RE0LD_0RB0LC_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RA0LD_1LE0RD_0LB0RC_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LA1RD_0RB0LE_0LA1RD_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RA1LD_0LB0RE_0RA1LD_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LA1RD_0RB0LE_0LA1RD_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RA1LD_0LB0RE_0RA1LD_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LA1RD_0RE0LC_1LC1LG_0LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RA1LD_0LE0RC_1RC1RG_0RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_06 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LA1RD_0RE0LC_1LC1LG_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RA1LD_0LE0RC_1RC1RG_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16427_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE0LA_0LG0RF_1RA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE0RA_0RG0LF_1LA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16427_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE0LA_0LG0RF_1RA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE0RA_0RG0LF_1LA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16427_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE0LA_1LG0RF_1RA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE0RA_1RG0LF_1LA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16427_10 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE0LA_1LG0RF_1RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE0RA_1RG0LF_1LA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16427_11 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE0RE_0LG0RF_1RA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE0LE_0RG0LF_1LA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_12 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LE0LD_0RE---_1RF1LG_0RB0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RE0RD_0LE---_1LF1RG_0LB0RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LE0RD_0RB1RD_0LA1RE_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RE0LD_0LB1LD_0RA1LE_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16427_14 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LG1RD_0RE1LE_1LA0RF_0RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7_17869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_00 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0RD_0LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0LD_0RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_01 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0RG_0LB0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0LG_0RB0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_02 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_0LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_0RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_03 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_1LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_1RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_04 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_1LB0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_1RB0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_05 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_1LB1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_1RB1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_06 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA1RG_0LB0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA1LG_0RB0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_07 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA1RG_1LB0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA1LG_1RB0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_08 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LG_0LF1RA_1RG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RG_0RF1LA_1LG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_09 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LG_1LF1RA_0RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RG_1RF1LA_0LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_10 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD0LC_0LE0LG_1RA---_1RA1RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD0RC_0RE0RG_1LA---_1LA1LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17869_11 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LD1RC_0RA1LE_1LF0LF_1LB1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1RD1LC_0LA1RE_1RF0RF_1RB1RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=1 d0=010111 d1=110111 d1a=11 *)
Lemma sbc7_17869_12 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE1LD_1LC1LG_---1RF_0RA1RC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE1RD_1RC1RG_---1LF_0LA1LC_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat A C D [0] [1] [1;1;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17869_13 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RE0LD_1LA0LF_0RE1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LE0RD_1RA0RF_0LE1LA_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17869_14 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1RA_0RF1LE_0LA1RB_0RE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1LA_0LF1RE_0RA1LB_0LE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

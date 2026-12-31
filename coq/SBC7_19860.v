(* SBC7_19860.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19860) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19860_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1LF1LD_0LA1RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19860_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1LF_1LE0LG_0LA0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD1RF_1RE0RG_0RA0RE_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19860_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1LF_1LE1RB_0LA0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD1RF_1RE1LB_0RA0RE_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19860_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1RE_0LC---_0RF0RA_0LG0LD_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19860_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1RE_0LC---_0RF0RA_0LG0LF_1LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19860_05 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1RE_1LE0LG_0LA0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD1LE_1RE0RG_0RA0RE_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19860_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1RE_1LE1RB_0LA0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD1LE_1RE1LB_0RA0RE_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19860_07 : ~halts (TM_from_str "1RB1LF_0RC0RC_0RD1RC_1LE1LF_1LA---_1LB0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_0LD1LC_1RE1RF_1RA---_1RB0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19860_08 : ~halts (TM_from_str "1RB1LF_0RC0RC_0RD1RC_1LE1LF_1LA0LG_1LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_0LD1LC_1RE1RF_1RA0RG_1RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19860_09 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RA_1LE0LG_1LA1RE_---0LG_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LA_1RE0RG_1RA1LE_---0RG_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19860_10 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD0LA_1LE1RG_1LA1RC_0LD0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19860_11 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD0LA_1LE1RG_1LA1RC_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19860_12 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD1LF_1LE0LG_1LA0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD1RF_1RE0RG_1RA0RE_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19860_13 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD1LF_1LE1RB_0LA0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD1RF_1RE1LB_0RA0RE_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19860_14 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD1LF_1LE1RB_1LA0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD1RF_1RE1LB_1RA0RE_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7_19594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19594_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LA0RD_0LG1LE_0RB---_0LG1LF_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RA0LD_0RG1RE_0LB---_0RG1RF_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19594_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_0RG0LE_1LA---_0LD1LC_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RB1LA_0LG0RE_1RA---_0RD1RC_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19594_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LD0LD_1RC1LE_1LA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RD0RD_1LC1RE_1RA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19594_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA0LG_1RD0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA0RG_1LD0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19594_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA0LG_1RD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA0RG_1LD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19594_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA0LG_1RD0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA0RG_1LD0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19594_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA1LG_1RD0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA1RG_1LD0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19594_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA1LG_1RD0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA1RG_1LD0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19594_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RA_1LA0LG_1RD0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LA_1RA0RG_1LD0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19594_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RA_1LA0LG_1RD0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LA_1RA0RG_1LD0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19594_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RF_1LA0LG_1RD0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LF_1RA0RG_1LD0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19594_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RF_1LA0LG_1RD0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LF_1RA0RG_1LD0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19594_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RG_1LA0LC_1RD0LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LG_1RA0RC_1LD0RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19594_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC1RG_1LA0LC_1RD0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC1LG_1RA0RC_1LD0RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19594_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC1RG_1LA0LC_1RD0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC1LG_1RA0RC_1LD0RA_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

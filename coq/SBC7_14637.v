(* SBC7_14637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14637_00 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RA1RD_1RE0LA_0RB---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14637_01 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RA1RD_1RE0LA_1LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14637_02 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LF0RD_0RE1LA_1LC1RF_1RD0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14637_03 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RF1LD_0LE0RA_1RC0RB_1LD1RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14637_04 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LD1RC_---1LE_1LF0RA_1LG1LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1RD1LC_---1RE_1RF0LA_1RG1RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14637_05 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LE0LD_1LC---_1RF0LB_1RG0RF_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14637_06 : ~halts (TM_from_str "1RB0RC_1LA0LG_1RA1RD_0RE1LG_0LF0RA_1LC0LB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C D [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;1;0;1;1] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14637_07 : ~halts (TM_from_str "1RB0RC_1LA0LG_1RF1LD_1LE0RE_0LC0RB_0RD---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1LF1RD_1RE0LE_0RC0LB_0LD---_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14637_08 : ~halts (TM_from_str "1RB0RC_1LA0RA_0LG1LD_0LE---_1LF1LB_1RB0LC_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_0RG1RD_0RE---_1RF1RB_1LB0RC_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14637_09 : ~halts (TM_from_str "1RB0RC_1LA0RA_0RD1LB_1LE1RF_0LF---_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14637_10 : ~halts (TM_from_str "1RB0RC_1LA0RA_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14637_11 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LF1RD_0LE1RG_1RA1LF_0LD1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14637_12 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0LE_1LF0RD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0RE_1RF0LD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14637_13 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0LE_1LF1LB_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0RE_1RF1RB_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14637_14 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0LE_1LF1LB_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0RE_1RF1RB_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

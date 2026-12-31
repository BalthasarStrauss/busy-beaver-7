(* SBC7_19955.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19955) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19955_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1RE---_1LF0LC_1RA0LE_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19955_01 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1RE---_1LF0LC_1RC0LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19955_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD1LC_1LE0LA_1LF1LA_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_0LD1RC_1RE0RA_1RF1RA_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19955_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD1LC_1LE0LA_1LF1LA_1RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_0LD1RC_1RE0RA_1RF1RA_1LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19955_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_0LE---_1LG0LF_0LC0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19955_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_0LE---_1RG0LF_0LC0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19955_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_0LE---_1RG0LF_1LD0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19955_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RG_0LE0RA_1LA1LF_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD1LG_0RE0LA_1RA1RF_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19955_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1RF_0LE---_1LA1LB_0RG0RA_0LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19955_09 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LA_1LE0LA_0LF1LG_1RD---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0RA_1RE0RA_0RF1RG_1LD---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19955_10 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LA_1LE0LA_1LF1LG_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0RA_1RE0RA_1RF1RG_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19955_11 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LA_1LE0LA_0LF1LG_1RD---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RA_1RE0RA_0RF1RG_1LD---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19955_12 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LA_1LE0LA_1LF1LG_1RC---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RA_1RE0RA_1RF1RG_1LC---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19955_13 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LC_1LE0LA_1LF1LA_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RC_1RE0RA_1RF1RA_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19955_14 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LC_1LE0LA_1LF1LA_1RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RC_1RE0RA_1RF1RA_1LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7_19859.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19859) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19859_00 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_0RG1RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19859_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RF_1RE0LC_1LA0RG_0LE0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19859_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RA_0LE---_0LF0LC_1RG0RC_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=0000 d1a=1 *)
Lemma sbc7_19859_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RA_1LE1RF_0LD1LB_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [0;0;0;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19859_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1LB1LF_0LG0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1RB1RF_0RG0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19859_05 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1LB1LF_0LG0RE_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1RB1RF_0RG0LE_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19859_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1LF0RD_0LG0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1RF0LD_0RG0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19859_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1LF1LF_0LG0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1RF1RF_0RG0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19859_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1LF1LF_0LG0RE_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1RF1RF_0RG0LE_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19859_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RD1LF_0LG0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LD1RF_0RG0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19859_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RD1LF_0LG0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LD1RF_0RG0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19859_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RD1LF_0LG0RE_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LD1RF_0RG0LE_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19859_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RE_1RC---_0RF0RA_0LG0LG_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19859_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1LF0LC_0LA0RE_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19859_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1LF0LC_0LA0RE_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

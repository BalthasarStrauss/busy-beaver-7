(* SBC7_14553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14553_00 : ~halts (TM_from_str "1RB0RB_0RC0LD_0LD0RG_1LE0RB_1RC1LF_0RB1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14553_01 : ~halts (TM_from_str "1RB0RB_0RC0LD_0LD0RG_1LE1LF_1RC1LF_0RB1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14553_02 : ~halts (TM_from_str "1RB0RB_0RC0LD_0LD1RF_1RE---_1LE0LF_0RG0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14553_03 : ~halts (TM_from_str "1RB0RB_0RC0LD_0RD0LA_1LE1RF_0RF---_1RC1LG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14553_04 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14553_05 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_0LE---_1RB1LF_0LB0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_0RE---_1LB1RF_0RB0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14553_06 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LA_0LE0RA_1LF1LF_0LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RA_0RE0LA_1RF1RF_0RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14553_07 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LA_0LE0RA_1RD1LF_0LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RA_0RE0LA_1LD1RF_0RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14553_08 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1LE_0LE---_0RG1LF_0LB0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1RE_0RE---_0LG1RF_0RB0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14553_09 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD0RG_0RB1RA_1LF0RB_1RC1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14553_10 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD0RG_0RB1RA_1LF1LD_1RC1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14553_11 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RE_0LE1RB_0RG0RF_0LC---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14553_12 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RF_1LA0RB_1LD1RB_0RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14553_13 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RF_1LA0RB_1LD1RB_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14553_14 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RG_1LA0RB_0RF1RB_0LC---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

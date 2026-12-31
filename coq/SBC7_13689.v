(* SBC7_13689.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13689) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13689_00 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RG_0LE---_0RG1LF_0LB1LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0LG_0RE---_0LG1RF_0RB1RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13689_01 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RG_0LE---_1LB1LF_0LB1LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0LG_0RE---_1RB1RF_0RB1RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13689_02 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RG_0LE---_1RB1LF_0LB1LB_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0LG_0RE---_1LB1RF_0RB1RB_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13689_03 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1LE_0LE---_0RG1LF_0LB1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1RE_0RE---_0LG1RF_0RB1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13689_04 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1LE_0LE---_0RG1LF_0LB1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1RE_0RE---_0LG1RF_0RB1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13689_05 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RA_0LE0LB_1RF1LF_1RC1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13689_06 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RA_0LE0LB_1RF1LF_1RF1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13689_07 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE0RA_1RB1LF_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE0LA_1LB1RF_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13689_08 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RC_1LE0RF_---1LF_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LC_1RE0LF_---1RF_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13689_09 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RE_0LE0LB_0RF0LB_0LA0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13689_10 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RE_0LE1LD_0RF0LB_0LA0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13689_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RE_0LE1RD_0RF0LB_0LA0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_13689_12 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LB_0RE0LG_1LF1RA_0LA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13689_13 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0RG_0RE0LG_1LF1RA_0LA---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_13689_14 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1RD_0RE0LG_1LF1RA_0LA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

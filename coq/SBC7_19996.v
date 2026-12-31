(* SBC7_19996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19996_00 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD1RC_1LE0RB_0RE1LF_0LA---_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_19996_01 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0LB_0LA0LE_0RG1LF_0RB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0RB_0RA0RE_0LG1RF_0LB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [1] [0;1] [1] [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_19996_02 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0LE_0LA0LE_0RG1LF_0RB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0RE_0RA0RE_0LG1RF_0LB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19996_03 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RA_0LG0LE_---0LF_1LD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19996_04 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RA_0LG0LE_1LD1RF_0LD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_19996_05 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RB_0LA0LE_0RG1LF_0RB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LB_0RA0RE_0LG1RF_0LB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19996_06 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RF_1LE0LD_0LA0RE_1LD0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LF_1RE0RD_0RA0LE_1RD0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19996_07 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RF_1LE0LD_0LA0RE_1LD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LF_1RE0RD_0RA0LE_1RD0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19996_08 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RF_1LE0LD_0LA0RE_1LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LF_1RE0RD_0RA0LE_1RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19996_09 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_1LF---_1LG0LA_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19996_10 : ~halts (TM_from_str "1RB1RA_0LB1RC_1RD0LG_0RE0RF_1LF1RC_0LC---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19996_11 : ~halts (TM_from_str "1RB1RA_0LC---_1LF0RD_1RE1LG_1RC0RE_1RA0LD_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19996_12 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LD_0RE1LB_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19996_13 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LD_0RE1LB_1LF1RG_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19996_14 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LD_0RE1LF_1LC1RG_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

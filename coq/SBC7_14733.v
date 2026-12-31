(* SBC7_14733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14733_00 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LG_0LE1RG_0RF1LC_0LA0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RG_0RE1LG_0LF1RC_0RA0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14733_01 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LG_0LE1RG_1RF1LC_0RC0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RG_0RE1LG_1LF1RC_0LC0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14733_02 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE0RB_1RG0LF_0RC1RD_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14733_03 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE0RG_0RF1LD_0LA0RB_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14733_04 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14733_05 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LB_1LE1RA_0LG0LF_0LE1LE_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14733_06 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LE_0LE1RF_0LG0RF_1LD0RA_1RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14733_07 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LE_1LA1LE_0LF0RE_1RC1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RE_1RA1RE_0RF0LE_1LC1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14733_08 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LF_1RE1RE_1LC0RA_0LG1RE_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14733_09 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RD_1LE1RA_0LG0LF_0LE1LE_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14733_10 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RG_1LE1RA_1LC0LF_0LE1LE_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14733_11 : ~halts (TM_from_str "1RB0RD_0RC0LA_0RD1LF_1LE1RD_0LB0LA_1LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_0LD1RF_1RE1LD_0RB0RA_1RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14733_12 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD0LG_0RE0LE_0LF1LE_1RB1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD0RG_0LE0RE_0RF1RE_1LB1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14733_13 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD---_0LE0RF_1RF1RC_0RG1LA_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14733_14 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD---_0LE0RF_1RF1RC_0RG1LA_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7_14339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14339_00 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LB_1LD0LE_0LF0RG_0LA1LE_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RB_1RD0RE_0RF0LG_0RA1RE_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14339_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LE_0LC1RF_1LC1RE_1RG1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14339_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LE_0LC1RF_1LC1RE_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14339_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LE_1LC1RF_1LC1RD_1RG1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14339_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LE_1LC1RF_1LC1RE_1RG1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14339_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE0LC_1LF1RD_0LA0LF_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE0RC_1RF1LD_0RA0RF_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_14339_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE0RC_1LF0LB_0LA0LF_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE0LC_1RF0RB_0RA0RF_1RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14339_07 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LD0LE_1LF0RF_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RD0RE_1RF0LF_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011101 d1a=01 *)
Lemma sbc7_14339_08 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_0LE1RA_0LA1RF_1LG0RG_1LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_14339_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RC0LF_0LA0LE_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14339_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LF_0LE0LA_0RF1RE_1LG0RG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RF_0RE0RA_0LF1LE_1RG0LG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14339_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RG_0LE1RA_1RB1RF_1LC0RB_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14339_12 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD0RG_1LE0RB_1RC0LF_0RC0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14339_13 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD1RB_1RE1LF_0RF---_1LC0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_0RD1LB_1LE1RF_0LF---_1RC0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14339_14 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD1RC_1LE0RA_1RG1LF_1LA---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_0RD1LC_1RE0LA_1LG1RF_1RA---_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

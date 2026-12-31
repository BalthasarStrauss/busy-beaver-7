(* SBC7_19174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_00 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0RB_1LE1RF_0LF0RA_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_01 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LB_1LE1RF_0LF0RA_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_02 : ~halts (TM_from_str "1RB0RG_0LC---_0LE0RD_1LC1RE_1RF0LA_0RD1LA_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_03 : ~halts (TM_from_str "1RB0RG_0LC---_0LF1LD_1RE1LB_1LF0RD_0RA0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RF1RD_1LE1RB_1RF0LD_0LA0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19174_04 : ~halts (TM_from_str "1RB0RG_0LC---_0LF1LD_1RE1LB_1LF0RD_0RA0LG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RF1RD_1LE1RB_1RF0LD_0LA0RG_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_05 : ~halts (TM_from_str "1RB0RG_0LC---_0LG0LD_1LE1RF_0LF0RA_1RG0RB_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_06 : ~halts (TM_from_str "1RB0RG_0LC---_0LG0RD_1LE1RF_0LF0RA_1RG0RB_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_07 : ~halts (TM_from_str "1RB0RG_0LC---_0LG1LD_1LE1RF_0LF0RA_1RG0RB_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_08 : ~halts (TM_from_str "1RB0RG_0LC---_0RF1LD_0LE0RA_1RC0LG_1LD1RE_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19174_09 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0LB_1RE1LE_1LF0RD_0RC0RA_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RD0RB_1LE1RE_1RF0LD_0LC0LA_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19174_10 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0LC_1RE0LG_1LC0RF_1RD0RA_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RD0RC_1LE0RG_1RC0LF_1LD0LA_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19174_11 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_1RE0LC_0RB1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19174_12 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_1RE0LC_1LC0RF_1RA1RD_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19174_13 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_1RE0LC_1LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19174_14 : ~halts (TM_from_str "1RB0RG_0LC---_1LE0LD_1LE1RF_0LF0RA_1RG0LG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

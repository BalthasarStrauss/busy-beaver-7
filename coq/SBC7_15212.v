(* SBC7_15212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15212_00 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RA_0LA0RE_1LF1RB_0LG1RD_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15212_01 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RA_0LA0RE_1LF1RB_0LG1RF_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15212_02 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RG_1RE0LE_0RF1LE_1RA0LG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15212_03 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1LA_1LE1RA_0LF1RE_0LA0LA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15212_04 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1LA_1LE1RA_0LF1RE_0LA0RE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15212_05 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1LA_1LE1RA_0LF1RE_1RE0LA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15212_06 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1LA_1LE1RA_0LF1RF_0LA0RE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15212_07 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15212_08 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1LF_1LC0RE_1RD1LE_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_0LD1RF_1RC0LE_1LD1RE_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15212_09 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LC_1RE1LC_0LA0RF_1RC1RA_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15212_10 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RA_0RG1LE_0LD1LF_0LA1RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LA_0LG1RE_0RD1RF_0RA1LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_15212_11 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RF_1RG0LE_0LC1LF_0RD0RA_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15212_12 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RG_0RB1LE_1RF0LB_0LA0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LG_0LB1RE_1LF0RB_0RA0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15212_13 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LC_0RE1RF_1LF1RA_1LC0RE_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15212_14 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LC_1LD1RE_1LC0RF_1LE1RA_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

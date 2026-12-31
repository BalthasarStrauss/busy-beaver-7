(* SBC7_16818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_16818_00 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RF_1LE1RA_0LF0RG_0LA0RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16818_01 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RG_1LE1RA_0LF0RG_0LA0RE_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_16818_02 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RG_1LE1RA_0LF0RG_0LA0RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16818_03 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RG_1LE1RA_0LF0RG_0LA1LE_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16818_04 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RG_1LE1RA_0LF0RG_0LA1RF_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16818_05 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RG_1LE1RA_0LF1RF_0LA0LG_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16818_06 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1LG_1LE1RA_0LF0RG_0LA0RB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16818_07 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1LG_1LE1RA_0LF0RG_0LA0RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16818_08 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RB_0LE1RA_1RF0LE_1LF0LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_16818_09 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RB_1LE1RA_0LF0RG_0LA0RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16818_10 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RB_1LE1RA_0LF1RG_0LA0RB_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16818_11 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RG_1LE1RA_0LF0RG_0LA0RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16818_12 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LF_0RE0RA_1RA0RF_0LF1LG_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16818_13 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LG_0LE1RD_0RF1LC_0LA1LB_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0RG_0RE1LD_0LF1RC_0RA1RB_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16818_14 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RC_0LE0LA_0RG1LF_0LG1LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LC_0RE0RA_0LG1RF_0RG1RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7_13637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13637_00 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE1LD_1LF0LD_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13637_01 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE1LD_1LF0LD_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13637_02 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE1LF_1LF0RB_0LA0RG_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13637_03 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE1RF_1LD1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13637_04 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE1RF_1LD1LF_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13637_05 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_1LE1LF_0RD1LE_0LA1RB_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LG_1RE1RF_0LD1RE_0RA1LB_1RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13637_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_1RE0LD_1LF0RB_0RF0LA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13637_07 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0LB_0LE1RF_1RF1LG_0RG0LA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0LD0RB_0RE1LF_1LF1RG_0LG0RA_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13637_08 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0LG_1LE1RF_0LF0RA_1RC0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13637_09 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG1RD_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13637_10 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG1RD_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13637_11 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG1RF_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_13637_12 : ~halts (TM_from_str "1RB0LD_0RC---_0RD1RB_1LE1RA_0LF0RA_0LG0RB_1LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13637_13 : ~halts (TM_from_str "1RB0LD_0RC---_0RD1RB_1LE1RA_0LF0RA_0LG0RB_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13637_14 : ~halts (TM_from_str "1RB0LD_0RC---_0RD1RB_1LE1RA_0LF0RA_0LG0RB_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

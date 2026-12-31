(* SBC7_16815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16815_00 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1RG_0RE0LD_1LF1LC_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16815_01 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1RG_0RE0LD_1LF1LC_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16815_02 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1RG_0RE0LD_1LF1LC_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16815_03 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1RG_0RE0LD_1LF1LC_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16815_04 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1RG_0RE0LD_1LF1LC_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16815_05 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LB_1LE0RG_0LF0LC_0LA0LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RB_1RE0LG_0RF0RC_0RA0RF_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16815_06 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LB_1LE0RG_0LF0LC_0LA0LF_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RB_1RE0LG_0RF0RC_0RA0RF_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16815_07 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LC_1LE1RA_0LF1RC_0LA0RG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16815_08 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LG_1LE1RA_0LF0RG_0LA0RB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16815_09 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LG_1LE1RA_0LF1RC_0LA0RB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16815_10 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RB_0LE1RA_1RF0LE_1LF0LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16815_11 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RB_0LE1RA_1RF0LE_1LF0LG_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16815_12 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RB_0LE1RA_1RF0LE_1LF0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16815_13 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RB_1LE1RA_0LF0RF_0LA0LG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16815_14 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RB_1LE1RA_0LF0RG_0LA0RG_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

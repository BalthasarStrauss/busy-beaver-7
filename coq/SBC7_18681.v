(* SBC7_18681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18681_00 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_0LC0RA_0RF0RD_1LB1RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18681_01 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RB_1RE0LA_0LE1RF_0RG0LF_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18681_02 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RB_1RE0LA_0LE1RF_0RG1LC_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18681_03 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE0LA_0LE1RF_0RG0LF_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18681_04 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE0LA_0LE1RF_0RG1LC_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18681_05 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_0RE0LA_1LF1LB_0LG1RD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LF_0LE0RA_1RF1RB_0RG1LD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18681_06 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_1RE1LD_1RF1LG_1LD1LB_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LG_1LE1RD_1LF1RG_1RD1RB_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18681_07 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LG_1LE1RF_0LF1RA_1RC1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18681_08 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RB_1LE1RA_0RF0LG_1RD1RG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18681_09 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RB_1LE1RF_0LF1RA_1RG1LE_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18681_10 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RC_1LE1RA_1LD0RA_0LA1RG_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18681_11 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RF_0RE0LA_1LF1LB_0LG1RD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LF_0LE0RA_1RF1RB_0RG1LD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18681_12 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RG_1LE1RF_0LF1RA_1RC1LE_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18681_13 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RD_0RE0LA_1LF0RF_0LG1LB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LD_0LE0RA_1RF0LF_0RG1RB_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18681_14 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RF_1LE0RG_0RC0LA_1RD0LC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

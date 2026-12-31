(* SBC7_17258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17258_00 : ~halts (TM_from_str "1RB1RG_0RC---_1LB0LD_0LD1LE_1LF0LF_1RA0RD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17258_01 : ~halts (TM_from_str "1RB1RG_0RC---_1LB0LD_0LD1LE_1LF1LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17258_02 : ~halts (TM_from_str "1RB1RG_0RC---_1LB0RD_0LD1LE_1LF0LC_1RA0RD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17258_03 : ~halts (TM_from_str "1RB1RG_0RC---_1LB0RD_0LD1LE_1LF0LF_1RA0RD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_17258_04 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_0LE1LC_1RB0LF_1LC1LB_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_0RE1RC_1LB0RF_1RC1RB_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_17258_05 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_1LE0LE_0LF1LD_1RB1LC_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_1RE0RE_0RF1RD_1LB1RC_0LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_17258_06 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_1LE0RC_0LF1LD_1RG0LC_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_1RE0LC_0RF1RD_1LG0RC_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17258_07 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_1RE0LC_0LD1RF_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17258_08 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RE_0LE0LA_1RF0LF_0RC1LD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17258_09 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RE_0LE1LG_0RF1LD_0LA0RB_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17258_10 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RF_0LE1LB_1RB1LD_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17258_11 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LE_0LC1RF_1LC1RE_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_17258_12 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LE_0LE0RA_1RC0LF_1LD0LG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;0;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17258_13 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LF_1RE1RF_1LD0RA_0LC1RG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17258_14 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RE_1RE1RG_0LE1LF_1LC0LC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

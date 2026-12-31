(* SBC7_16295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16295_00 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RC_1LD1LE_0LG0LF_1LE0LA_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE0RA_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_16295_01 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RF_1LE1RA_0LF1LG_1RE0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16295_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LE_0RG0LA_0LA0RF_1RD1LF_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16295_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RA_1LE1LD_1RC0LF_0LC0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LA_1RE1RD_1LC0RF_0RC0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16295_04 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_0RF0LE_1RF0LE_0LA1RG_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16295_05 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RA0RE_1RG1LF_1RE0LF_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G D [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_16295_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_0LE0LA_0LA0LC_1RG0LC_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16295_07 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RE0LD_0LA0LG_0RE1RB_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1LE0RD_0RA0RG_0LE1LB_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16295_08 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_0RF0LE_1RF0LC_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16295_09 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1RE0RA_1LF0RB_0RG1RC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16295_10 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LE_0LE0LA_0LF0RE_1RB0LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1RE_0RE0RA_0RF0LE_1LB0RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C F C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16295_11 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LF_0RG0LA_0LA1RD_0RE0RC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16295_12 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LF_0RG0LA_0LA1RD_0RE0RC_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16295_13 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LF_0RG0LA_0LA1RD_0RE0RE_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16295_14 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LF_0RG0LA_0LA1RD_1RG0RE_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7_17095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17095_00 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RF_0LE0LE_0LF1RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17095_01 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RG_0RE0LE_1LF---_1LC0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17095_02 : ~halts (TM_from_str "1RB1RE_1RC---_0RD1LA_1LE0RA_0LF0RB_1LG0LF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17095_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LA_1RG1LE_0RF1RC_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17095_04 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LA_1RG1LE_0RF1RC_0RG0LC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17095_05 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LA_1RG1LE_0RF1RC_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17095_06 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LD_1LE1LC_1LF0RA_1LG1RF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RD_1RE1RC_1RF0LA_1RG1LF_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17095_07 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0RG0LE_0RF1LF_0LA0LC_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17095_08 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RF_0LA0LE_1RF1LD_0RD0LG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17095_09 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_0LA0LE_0LE0LF_1LC1LB_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_0RA0RE_0RE0RF_1RC1RB_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_17095_10 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LE_0LA0LC_0RD1RF_0RA0RG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C D [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_17095_11 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LE_0LA0LC_0RD1RF_0RA0RG_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C D [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_17095_12 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LE_0LA0LC_0RD1RF_0RA0RG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C D [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17095_13 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LF_0LF0LA_0LC1LB_0LG0RF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD1RF_0RF0RA_0RC1RB_0RG0LF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C G C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17095_14 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LF_1RA0RA_0RF0RD_0LG0RC_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

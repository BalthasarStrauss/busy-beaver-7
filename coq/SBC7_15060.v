(* SBC7_15060.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15060) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_15060_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RF_1LG1LE_0LD0LA_1LE0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LF_1RG1RE_0RD0RA_1RE0LE_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D A [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15060_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_0RC1LE_1LF0RD_1RA0LD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_15060_02 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_1RA0LE_0LA1LD_0RC0LE_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;1;1] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_15060_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_1RA0LE_0LA1LD_0RC0LE_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;1;1] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15060_04 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15060_05 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15060_06 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15060_07 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LG_0RE1LA_1LF1RC_0LC0RD_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15060_08 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LG_1LE0RD_0RA1LE_1RB0LA_1LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15060_09 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RF_0LE1RG_0LA0RF_1LD1RD_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15060_10 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RF_0LE1RG_0LA1RE_1LD1RD_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15060_11 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0LE_1LE1RA_0LB0RG_0LD---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_15060_12 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB0LG_0LD---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_15060_13 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB0LG_0LD---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_15060_14 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB0LG_0LD---_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

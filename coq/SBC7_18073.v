(* SBC7_18073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18073_00 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD1RG_0RC---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18073_01 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD1RG_0RC---_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18073_02 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RF_0RD1RF_0RG---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18073_03 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD---_0LB0RG_1LF0RC_1RF0LG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18073_04 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD---_1LD0RE_0RF1LF_0LG0RC_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18073_05 : ~halts (TM_from_str "1RB0LB_0RC1RF_0RD---_1LC0LE_1LF0RG_1LA1RE_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18073_06 : ~halts (TM_from_str "1RB0LB_0RC1RF_0RD---_1LE0LG_1RA0RF_1LA1RG_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18073_07 : ~halts (TM_from_str "1RB0LB_0RC1RF_0RD0RF_0RE0LG_0LF---_1LA1RG_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18073_08 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA---_0RF1RG_0LA0RB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18073_09 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RG_0LA---_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18073_10 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD0RG_0RC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18073_11 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RF_0RD1RG_0RC0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18073_12 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RF_0LA0LE_0RG1RC_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18073_13 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0RF_0RE0LD_1LF---_1LA1RG_0RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18073_14 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0RF_0RE0LD_1LF---_1LA1RG_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

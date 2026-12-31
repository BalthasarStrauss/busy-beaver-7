(* SBC7_18099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18099_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_0LE1LA_1RF0RF_1RA1RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18099_01 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD1RG_1LA0RC_0LF1LE_1RB---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18099_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RG_1LE0RB_0LF0LA_1RF0RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18099_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---0LE_1LA1RE_1RG1RB_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18099_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1LA0LE_1LF0RE_0RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18099_05 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1LA1LE_1LA0RA_0RA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_18099_06 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD1RF_1LE1LF_1LB1LC_0RA0LG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18099_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LA0RE_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18099_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LA1LE_1LA1RD_---1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18099_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_1LC1RC_0RA0RF_1RC1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18099_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LE1RC_1LA---_0RA0RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18099_11 : ~halts (TM_from_str "1RB0LD_1RC1RC_0RD0LG_1LE1RF_0LA0LC_1LE0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18099_12 : ~halts (TM_from_str "1RB0LD_1RC1RC_0RD0RF_1LE0RB_0LA1LD_1RA0RG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_18099_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LB0RB_1LE0LG_0RG1LF_0RA1LA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18099_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

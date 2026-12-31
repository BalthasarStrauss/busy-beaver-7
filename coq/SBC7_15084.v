(* SBC7_15084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15084_00 : ~halts (TM_from_str "1RB0RF_1RC1RC_0LD---_0LF0LE_1RF1LD_0RG1RA_1LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15084_01 : ~halts (TM_from_str "1RB0RF_1RC1RC_0LD---_0LF0LE_1RF1LD_0RG1RA_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15084_02 : ~halts (TM_from_str "1RB0RF_1RC1RC_0RD0RA_0LE0RG_0LA0RF_1LD1RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15084_03 : ~halts (TM_from_str "1RB0RF_1RC1RC_0RD0RA_0LE0RG_0LA1RE_1LD1RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15084_04 : ~halts (TM_from_str "1RB0RF_1RC1RC_0RD0RA_1LE0LD_0LF1LE_1RG1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15084_05 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0LC_0RE1RG_1LF1RG_1LC0RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15084_06 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0LC_1LE1RG_1LC1RF_---0RD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15084_07 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0LC_1LE1RG_1LC1RF_0RA0RD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15084_08 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0LE_1LC1RF_---1LF_0RG1LG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15084_09 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0RA_0LE0RG_0LF1LE_1RA1RC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01110 d1=11110 d1a=1 *)
Lemma sbc7_15084_10 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0RA_0LE1LG_1RA1LE_1RA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;0;1;1] [0] [0;1;1;1;0] [1;1;1;1;0] [0;0;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15084_11 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RG_0LE0LF_0LA0RF_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15084_12 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RG_0LE1LF_0LA0RF_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15084_13 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RG_0LE1RC_0LA0RF_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_15084_14 : ~halts (TM_from_str "1RB0RF_1RC1RD_0LD0LF_1RF1LE_1RD1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

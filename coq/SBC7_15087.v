(* SBC7_15087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15087_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LE_1LE---_0LF1LE_1RF1RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15087_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RF1LC_1LD0LC_0LA0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15087_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RE_1RA0LC_0LB---_1LA1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15087_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RE_1RA0LC_0LB1RF_0LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15087_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RE_1RA0LC_1LD0RB_0LA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15087_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15087_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD---_0LE1RG_0LA0RF_1LD0LG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15087_07 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD---_0LE1RG_0LA0RF_1LD1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15087_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD---_0LE1RG_0LA1RE_1LD0LG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15087_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD---_0LE1RG_0LA1RE_1LD1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15087_10 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LC_0LE---_0LF1LE_1RA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15087_11 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_0LE---_1LA0LF_0RB1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15087_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_0LE---_1LA0LF_0RE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15087_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_0LE---_1LA0LF_0RF1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15087_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

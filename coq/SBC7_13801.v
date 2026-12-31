(* SBC7_13801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13801_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RG0LE_1LA1RC_0RB---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13801_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RG0LE_1LA1RE_0RB---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13801_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_---0LE_1LA1RC_0RG0LG_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13801_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_---0LE_1LA1RE_0RG0LG_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13801_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_---1LE_0RF0LD_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13801_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RD1LE_0LC0LF_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13801_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RD1LE_0LC0LF_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13801_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RD1LE_0LC1LF_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13801_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RD1LE_0LC1RA_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_13801_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RD1LE_0LC1RA_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13801_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC0LF_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13801_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1LF_0RG---_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13801_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1LF_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13801_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1RA_0RG---_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13801_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1RA_0RG---_1LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7_17211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17211_00 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LD_1LE0LG_1RA0RE_1LG0RC_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F A [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17211_01 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LD_1LE0LG_1RA0RE_1LG0RC_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F A [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_17211_02 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LE_1RE0RB_0LA0RC_1LG0LD_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;1;0;1] [1;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17211_03 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LG_1LE1RA_1RA0LA_1LE0RC_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17211_04 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LG_1LE1RA_1RA0LA_1LE0RC_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17211_05 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LA0RC_0LF0LG_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17211_06 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LA0RC_0LF0LG_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17211_07 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LA0RC_1LF1RG_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17211_08 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LA0RF_0LG0RB_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17211_09 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RG_1LE0RE_0LA0LF_1LE0RB_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17211_10 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RF_1RA0LE_1LD1RC_1RE1RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17211_11 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LA_0LA0LE_1RG1LD_1RD0RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17211_12 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RE_0LA1LD_0RC0RF_0LD0RG_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17211_13 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RE_0LA1LD_0RC0RF_0LD0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17211_14 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RE_1RA0LC_1LD0RF_1RC1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

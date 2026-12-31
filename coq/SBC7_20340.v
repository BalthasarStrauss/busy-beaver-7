(* SBC7_20340.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20340) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20340_00 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RB_1LF1RE_---0RC_1RC0LF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20340_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RD_0RB0LE_1LA1LF_1RB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20340_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RD_0RB0LE_1LA1LF_1RB0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20340_03 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_0LE0LE_0LA1LE_1RD0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20340_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD---_1LE0RA_1LF1LE_1RD0LE_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20340_05 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD1RF_1LD0LE_0LA1LE_1RD0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20340_06 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RA_0RE0LD_0LC1LB_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20340_07 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RA_1RC0LE_1LD1RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20340_08 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD1LE_1LB1RE_0LA0LB_0RG---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20340_09 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD1LE_1LD1RE_0LA0LB_0RG---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20340_10 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD1LF_1RE1RF_0LB---_0RG0LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20340_11 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD1LF_1RE1RF_1LA---_0RG0LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20340_12 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD1LF_1RE1RF_1LD---_0RG0LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20340_13 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0RE1LE_1RA0LG_0RD0LD_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20340_14 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0RE1LE_1RA0LG_0RD0LD_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

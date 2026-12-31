(* SBC7_20185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20185_00 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1RG_1RB0LE_1LA1LD_0LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20185_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1RG_1RB0LE_1LA1LD_0LA---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20185_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1RG_1RB0LE_1LA1LD_0LD---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20185_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1RG_1RB0LE_1LA1LD_0LD---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20185_04 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1RG_1RB0LE_1LA1LD_0LD---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_20185_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_1RD0LE_0LC---_1RF1LF_1RG0LC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20185_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA---_1RE0LF_1LF0RA_1LD1LF_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_20185_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE---_1RC0LF_1LE1LC_0RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_20185_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RF_1LE0LA_0LA0LD_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;1;0;1;0;1] [1;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20185_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA---_1RF0LE_1LD1LE_0RA0RA_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20185_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA---_1RF0LE_1LD1LE_1LE0RA_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20185_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RG_1RC1LE_1RF0LE_0LD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_20185_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_1RF0LC_1LB1LC_0LF1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_20185_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_1RF0LC_1LB1LC_1RB1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20185_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_0LF0RE_---1LD_1LB0LC_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

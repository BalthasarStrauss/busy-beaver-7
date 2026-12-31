(* SBC7_18425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18425_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_0RE0LE_1RF1LA_0LA---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18425_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_0RE0LE_1RF1LA_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_18425_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_1RB0LE_1RF1LA_0LA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18425_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_1RB0LE_1RF1LA_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18425_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RE_0LE0RA_1RF1LD_0RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18425_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18425_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_0RE1RE_1LF0LC_1RC0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18425_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RA_0RE1RE_1LF0LE_1RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18425_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RF_0LE1RD_1LA1RE_0RB0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18425_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RF_0LE1RE_1LA1RE_0RB0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18425_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0RA_0LE1LE_1LF0LC_1RC0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18425_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1LE_1LE1RA_0LF0RB_0LA0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18425_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1LE_1LE1RA_0LF0RB_0LA0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18425_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1LE_1LE1RA_0LF0RB_1RE0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18425_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1LE_1LE1RA_0LF0RB_1RE0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

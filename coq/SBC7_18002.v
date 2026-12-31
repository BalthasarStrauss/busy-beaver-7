(* SBC7_18002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18002_00 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LB_0RF---_1RA0LG_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18002_01 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD0RC_1LE1RB_0LD0LF_0LA1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18002_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1LF_1RB1RG_---1RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18002_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0RC0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18002_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0RC0RF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18002_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD1RF_1LA---_0LA0LF_0RG0RB_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18002_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RB_0RA1LF_---1RG_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18002_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18002_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD---_1RE0LB_1LF0RG_1LD0LB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18002_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD0LF_0LB1RF_0LA0RF_0RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18002_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB0RF_0LA1LA_1RG0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18002_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB1RF_0LA0RF_1RG0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18002_12 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB1RG_0LA0RF_1LE0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18002_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC0RG_0LA0RF_1LB0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18002_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RF_0LA0RF_1RG0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

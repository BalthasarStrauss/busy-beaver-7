(* SBC7_6618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6618_00 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1RE---_0LE1LF_1RG0LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6618_01 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB1LD_0RE---_1LF0LE_1RG0LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6618_02 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB1LD_1RD0LE_---1LF_1RG0LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_6618_03 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB1RD_0LD0LE_1LF---_1RG0LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6618_04 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB1RD_0LE---_1LA1RC_1RA0LD_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_6618_05 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB1RD_0LE---_1LF0LE_1RG0LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_6618_06 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LC0LD_0LE---_1LF1LC_0RA1RF_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6618_07 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LE_0RC0RF_1LF---_1RG0LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_6618_08 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RA_0LE---_1LF0LC_0RC1LA_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_6618_09 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RA_0LE---_1LF0LC_0RC1LA_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6618_10 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RA_0LE0RC_1LF0LC_1RC0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6618_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RA_0LE1LD_1RF0LF_1RG---_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6618_12 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RA_1LE---_1RB0LB_0LC1RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_6618_13 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RG_0LE---_1LF1LE_0RC1LA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6618_14 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE---_1LA0LF_0RC1LD_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

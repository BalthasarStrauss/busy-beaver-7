(* SBC7_6068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_00 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LF_1LB0RA_0LD---_0RD1LG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6068_01 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RA_---0LE_1RE1LF_0LB1RG_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=01111 *)
Lemma sbc7_6068_02 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RE_0RD1LE_1RF0LC_---1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6068_03 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LD_1RF1LE_0LA0LD_1RG1RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6068_04 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LG_1LF0LA_0LC1RA_0RE0LE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6068_05 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RA_1LF0LA_0LF---_0RG0LG_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_06 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_0LF0RG_0RA1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_07 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_0LF1RG_0RA0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_0LF1RG_0RA1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_09 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_0LF1RG_0RA1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_10 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_0LF1RG_0RA1LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_11 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_1RB0RG_0RA1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_12 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_1RB1RG_0RA0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_13 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_1RB1RG_0RA1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6068_14 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RA0LC_1RB1RG_0RA1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

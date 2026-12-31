(* SBC7_11480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11480_00 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LD1RE_1RG1LC_---0RF_0LC0RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11480_01 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LD1RF_0RA0LE_1LA1LE_0LA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11480_02 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LD1RF_0RA0LE_1LA1LE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11480_03 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LD1RF_0RA0LE_1LA1LE_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11480_04 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA---_0RF0LE_1RG1LF_0LE0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11480_05 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA---_0RG0LE_0LF1LE_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11480_06 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA---_0RG0LE_0LF1LE_1RG1RC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11480_07 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA---_0RG0LE_1RF1LE_0RA1LD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11480_08 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA---_0RG0LE_1RF1LE_0RA1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11480_09 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA---_0RG0LE_1RG1LF_0LE1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_11480_10 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA0LE_1RF0LC_---1LD_0RG0RF_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [1;0;0;1;0;0] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11480_11 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LD0RA_1LF0RE_---0RC_1RC0LG_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11480_12 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LD0RA_1LF0RE_---0RC_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11480_13 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LD0RD_0RF0LE_0LC0LD_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11480_14 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

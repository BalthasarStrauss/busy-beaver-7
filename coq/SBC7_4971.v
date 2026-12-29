(* SBC7_4971.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4971) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4971_00 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD---_0LE1RG_1RD0LF_1LE1LF_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4971_01 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD0LA_1LE1RF_0LF1RB_1RC1LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4971_02 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD1LA_1LE1RF_0LF---_1RC0LG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4971_03 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD1LE_1LB1RF_0LF---_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4971_04 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD1LE_1LE1RF_0LF---_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_4971_05 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD1RB_0LE1RA_0LF1LD_1LC1RD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4971_06 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD---_1LE1LD_1RF0LD_0LE1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4971_07 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD---_1LE1LD_1RF0LD_0RC1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4971_08 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD---_1LE1LD_1RF0LD_1LB1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4971_09 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD---_1LE1LD_1RF0LD_1LE1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4971_10 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD---_1LE1RG_1RD0LF_1LE1LF_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4971_11 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD0RE_0RE0LF_1RA0LF_1LG---_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4971_12 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RC_1LE0RE_0LF0LC_1RA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4971_13 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RE_0LE---_1RG0LF_0RC1LD_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_4971_14 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RE_0LE0LF_1RB0LF_1RF1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7_6188.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6188) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6188_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LD1LE_1RF1LG_---0LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6188_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LE1RA_1RF1LE_---0LG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6188_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_1LC1LE_1RF1LG_---0LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6188_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_1LD1LE_1RF1LG_---0LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6188_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LF_0LE---_0LF1LE_1RG1RB_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6188_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LG_0LE---_0LF1LE_1RF1RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6188_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LG_0LE---_0LF1LE_1RF1RB_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_6188_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1RE_0LE0LE_1RG1LF_0LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6188_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1RE_0LE0RF_1RG1LF_0LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_6188_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1RF_0RE---_1LF0RB_1LB0LG_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6188_10 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD0RA_1RE---_1LF0LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=1 *)
Lemma sbc7_6188_11 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1RA_0RE---_0LF0LG_1LE1LC_1LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_6188_12 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD0LE_0RC0LA_1LF0LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_6188_13 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD0LE_0RC0LA_1LF0LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_6188_14 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD0LE_0RC0LA_1LF1LG_1RA0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

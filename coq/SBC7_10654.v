(* SBC7_10654.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10654) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10654_00 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10654_01 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10654_02 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1LC_0LA0LE_1RF1LD_1RG1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_10654_03 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1RD_1LE0RB_1RA0LC_0RG0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_10654_04 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1RD_1LE0RB_1RA0LC_1RG0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_10654_05 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD---_1LE1RG_1LF0LD_0LB1RF_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_10654_06 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10654_07 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD---_1LE0LB_1RF1LD_0LC0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10654_08 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD---_1LE0LB_1RF1LD_1LC0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10654_09 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LB_1LE0LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10654_10 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LB_1LE1RB_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10654_11 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LC_1LE1RB_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10654_12 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LD_1LE1LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10654_13 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LD_1LE1RB_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10654_14 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0LD_1LE1RB_1RF1LC_1RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

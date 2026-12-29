(* SBC7_1678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1678_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LD1LC_1RD1RE_0RA0RF_1RA0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1678_01 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LD1LC_1RD1RE_0RA0RF_1RE1RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1678_02 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LD1LC_1RD1RE_1LB0RF_1RE0RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1678_03 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LE0RD_0RA1LC_0LF1RD_1RC1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1678_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LE0RD_1RF1LC_0LD0RE_0RA0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1678_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LE0RD_1RF1LC_0LD0RF_0RA0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1678_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LE0RD_1RF1LC_0LD0RF_0RA1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1678_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LE0RD_1RF1LC_0LD0RF_0RA1RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1678_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LE0RD_1RF1LC_0LD1RF_0RA0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1678_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LE1LD_1RE0RA_---1RF_1RB1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1678_10 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1LE_0RA---_1RD1LC_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1678_11 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1LE_0RA---_1RD1RB_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1678_12 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD1LC_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1678_13 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD1LC_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1678_14 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD1LC_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

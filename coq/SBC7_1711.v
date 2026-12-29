(* SBC7_1711.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1711) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1711_00 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1711_01 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1711_02 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1711_03 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1711_04 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1711_05 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD0RG_0LE1LD_1RA1RF_0RA0RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1711_06 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD0RG_0LE1LD_1RE1RF_0RA0RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_1711_07 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD1LD_1RA1LE_---0LF_0RG1LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1711_08 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD0RB_1RE1RA_0LF---_1LG0LA_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1711_09 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD---_0LE1LD_1RF1RG_1RB0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1711_10 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD---_0LE1LD_1RF1RG_1RB0RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1711_11 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD0LD_1LE1LC_1RF0RA_1LC1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1711_12 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD0RE_0LE1LD_1RF1RG_1RB---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1711_13 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD0RE_0LE1LD_1RF1RG_1RE---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1711_14 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD---_0RE0RC_1RF1RB_0LB1LG_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7_12539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12539_00 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB---_1RF1LE_0LD1RB_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12539_01 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0LF_1LF0RE_---0LF_1LB0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_12539_02 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0LF_1RE1LC_0RE1RF_0RA0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12539_03 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0RE_0RA1LE_1LF0LD_1RC1RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12539_04 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB1LC_1RA1RE_1LC0LF_---1LE_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12539_05 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB1LC_1RA1RE_1RC0LF_---1LE_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12539_06 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB1LG_1LF0RE_---0LF_1LB0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12539_07 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB1RE_0LA1LD_---0RF_0LD0RC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12539_08 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0LE1LD_1RF1LD_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12539_09 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0LE1LD_1RF1LD_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12539_10 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0LE1LD_1RF1LD_0RA0RF_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12539_11 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0LE1LD_1RF1LD_0RA0RF_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12539_12 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0LE1LD_1RF1RC_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12539_13 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0LE1LD_1RF1RC_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12539_14 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0LE1LD_1RF1RC_0RA0RF_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7_6893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6893_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6893_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6893_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6893_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6893_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6893_05 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6893_06 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6893_07 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RF0LE_1LB0LC_0RC0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6893_08 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6893_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6893_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6893_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6893_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6893_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6893_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

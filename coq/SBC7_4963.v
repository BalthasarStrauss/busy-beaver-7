(* SBC7_4963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4963_00 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB0LE_1RC1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4963_01 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB0LE_1RC1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4963_02 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB0LG_1RC0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4963_03 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB0LG_1RC0LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4963_04 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LE0RF_1LB0LE_1RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4963_05 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_0RE---_1LA1RA_1LD1LG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4963_06 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE---_0RF1LA_1RA1LG_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4963_07 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE---_1RC1LA_1RA1LG_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4963_08 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE0LG_1RC0LD_1RA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4963_09 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE0LG_1RC0LD_1RA1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4963_10 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE0LG_1RC0RF_1RA1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4963_11 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE0LG_1RC1RF_1RA1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4963_12 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE0LG_1RE0RF_1RA1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4963_13 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE1RA_1RC1LA_1LG0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4963_14 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RF_1LE1RA_1RC1LA_1LG1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

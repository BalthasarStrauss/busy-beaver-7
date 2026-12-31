(* SBC7_12520.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12520) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC1RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_0LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12520_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12520_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12520_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12520_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12520_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

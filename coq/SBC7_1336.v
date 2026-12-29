(* SBC7_1336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_1336_00 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0LE_0LE0RG_1LA1RB_1RD---_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1336_01 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RA_0LE0LC_1RA1LE_1RG---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_02 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RE_0LA0RB_1LF0LC_1RG---_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1336_03 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RA_1LE1LB_1RF1RA_0LC0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_04 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0LF0RE_0LC1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_05 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0LF1RD_0LC1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_06 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_0LF1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_07 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_0LG---_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_08 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_0LG---_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_09 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_0LG---_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_10 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_0LG---_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_11 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_0LG---_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_12 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_1LF0RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_13 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_1LG---_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1336_14 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_1LG---_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

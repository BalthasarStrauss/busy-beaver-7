(* SBC7_3499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3499_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1LG_0RC1LD_1LD0LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1111 d1=1010 d1a=1 *)
Lemma sbc7_3499_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1LG_1LA1LD_1RC0RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3499_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1RF_0RC1LD_0RC0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_3499_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1RF_1RE1LD_0RG1LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [0;1;0;1;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3499_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1RG_0RC1LD_0RC---_1RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3499_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1LB1LD_0RC0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3499_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1LF1LD_0RC0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3499_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1RA1LD_0LG0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3499_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1RA1LD_0RC0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3499_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1RA1LD_0RC0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_3499_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1RB1LD_0RC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_3499_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1RB1LD_0RC0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3499_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1RB1LD_0RC0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3499_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1RB1LD_1LC0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_3499_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LE1LB_1RE1LD_0RC0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

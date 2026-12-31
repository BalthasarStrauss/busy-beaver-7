(* SBC7_11318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11318_00 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE1RE_1LC0RA_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11318_01 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE1RG_1LB0RA_1RA1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11318_02 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE1RG_1LB0RA_1RA1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11318_03 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE1RG_1LC0RA_1RA1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11318_04 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE1RG_1LC0RA_1RA1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11318_05 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0RA_1RC1RE_1LB---_1RA1LG_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11318_06 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD1LA_0RE1LG_1LA1RG_1RE---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100001 d1=111001 d1a=111 *)
Lemma sbc7_11318_07 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LB0LD_1LA1LE_---1LC_1RB0RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;1;1;0;0;1] [1;1;0;1;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11318_08 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LC0RA_1LE0LA_1RC0LD_0RC1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11318_09 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0RA_0LE0LG_0RA0LC_1RC---_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11318_10 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0RA_0LE0LG_0RA0LC_1RC---_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11318_11 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0RA_0LE0LG_0RA0LC_1RC---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11318_12 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0RA_0LE0LG_1RF0LC_1RC---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11318_13 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11318_14 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

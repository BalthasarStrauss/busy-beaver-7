(* SBC7_10588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LE_1RA1LC_1LB1LC_0RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_01 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LE_1RA1LC_1LB1LC_0RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_02 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LE_1RA1LE_1LB1LC_0RA0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_03 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LE_1RA1LE_1LB1LC_0RA0RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_04 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LE_1RA1LE_1LB1LC_0RA1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_10588_05 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LF_0LF0LE_0RF1LC_1RD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_06 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LG_1RA0LE_---0LF_0RA0LC_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_07 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LG_1RA0LE_---0LF_0RA0LF_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_08 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LG_1RA0LE_---0LF_0RA0RA_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_09 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LG_1RA0LE_---0LF_0RA1LG_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_10 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LG_1RA0LE_---0LF_0RA1RB_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_11 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LG_1RA1LE_---0LF_0RA1LB_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10588_12 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LG_1RA1LE_---1RF_0RA0LF_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_10588_13 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RA_0RE0LD_1LC1LF_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_10588_14 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RG_1LF1LE_1RC1LC_1RA1RF_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7_11381.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11381) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11381_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LE0LD_1LC1LG_1RB1LE_1RA0RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_11381_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF1LD_0LE0RG_1LC0RF_0RA0LF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_03 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_06 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC0RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_07 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC1RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_08 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC1RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC1RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11381_11 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LG0RA_1LE0LA_1RC0LD_0RC1RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11381_12 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1LE---_0LC1LE_0RC0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11381_13 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE---_0LC1LE_0RC0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11381_14 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_0LE0RG_0RB1RA_0RE0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

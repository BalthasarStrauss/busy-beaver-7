(* SBC7_6577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6577_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LE_1LB0RF_1LC1RB_1RA---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6577_01 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LE_1LB0RF_1LC1RB_1RA---_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6577_02 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LB1RF_1LC1LB_1RA0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6577_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LB1RF_1LC1LB_1RA1LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6577_04 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LB1RF_1LC1RE_1RA0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6577_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LE---_1RF1LD_0RA1LB_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6577_06 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LE---_1RF1LD_0RA1LB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6577_07 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LA_1LB0RF_0LE1LC_1RA---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6577_08 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LA_1LB0RF_0LE1LC_1RA---_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6577_09 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LA_1LB0RF_0RD1LC_1RA---_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6577_10 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LA_1LB0RF_1LC1LC_1RA---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6577_11 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LA_1LB0RF_1LC1LC_1RA---_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6577_12 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LA_1RE0RF_1LB1LC_1RA---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6577_13 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_0LE---_1RF1LE_1RC1LB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6577_14 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_0LE---_1RF1LE_1RC1LB_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

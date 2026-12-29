(* SBC7_6420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6420_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RC_1LG0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6420_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RE_1LB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6420_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RE_1LG0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6420_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RF_1LB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6420_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RF_1LG0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6420_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RG_1LB0RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6420_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LG1LE_1LB---_1LB0RB_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6420_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LG1LE_1LB---_1LB0RB_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6420_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LG1LE_1LB---_1LB0RB_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6420_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LG1LE_1LB---_1LB0RB_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6420_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_---1RE_1RA1LG_1LC0LF_0LG1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6420_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_0LG1RE_1RA1LD_1LC0LF_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6420_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_0RA1LB_1LF---_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6420_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_1LB0LC_1RF0LC_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6420_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_1LB0LC_1RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

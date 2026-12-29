(* SBC7_7333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7333_00 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1LC1RE_1RF0RD_1RG0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7333_01 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1LC1RE_1RF0RD_1RG0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7333_02 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1LC1RE_1RF0RD_1RG0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7333_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1LC1RE_1RF0RD_1RG1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7333_04 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1RE1RF_0LB---_1RG0RG_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7333_05 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1RE1RF_1LB---_1RG0RG_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7333_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1RE1RG_1RF1RF_0LB---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7333_07 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_0LA---_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7333_08 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_1LB1RF_---0LB_0RG0RC_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7333_09 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_1LB1RF_---0LB_0RG0RC_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_7333_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_1LB1RF_---0LB_1RG0RC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7333_11 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_1LB1RF_0RF0LB_0RC0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_7333_12 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_1LB1RF_0RF0LB_0RC1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7333_13 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE---_0RG0RF_0RC1LA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7333_14 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE---_0RG0RF_0RC1LC_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7_3497.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3497) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3497_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1RA0LE_0LD1LE_1RG0RG_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3497_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1RA0RF_0RD1LA_1LG1RD_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3497_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1RA0RG_0LB1LA_1RG1LF_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3497_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RG_1LA1LD_1LC---_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3497_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LC_0LE---_0LF1LA_1RF1RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3497_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1LD_0LF1LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3497_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1LD_0LG0RB_1LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3497_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1LD_0LG0RF_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3497_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1LD_0LG0RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_3497_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LE_1RE1LD_1LB0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [0;1;0;1;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3497_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LF_0RC1LD_0LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3497_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LF_0RC1LD_0LD0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3497_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LG_0RC1LD_0LD---_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1111 d1=1011 d1a=01 *)
Lemma sbc7_3497_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LG_0RC1LD_1RC---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1] [1;0;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1111 d1=1101 d1a=- *)
Lemma sbc7_3497_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LG_1LA1LD_1RC---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

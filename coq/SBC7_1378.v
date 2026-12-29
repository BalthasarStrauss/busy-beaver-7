(* SBC7_1378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1378_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0RD---_0LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1378_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0RD---_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1378_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0RD---_1LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1378_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0RD---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1378_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0RD---_1RG1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1378_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_1RG---_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1378_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1LC1RF_0RG---_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1378_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1LG0RF_0LE---_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1378_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1LG1RF_0RD---_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1378_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1RA0RF_1RG---_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1378_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1RD1RF_0RG---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1378_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1RG0LF_0RE0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1378_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1RG0RF_0LE---_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1378_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1LE_---1RF_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1378_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1LE_---1RF_0RG0RE_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

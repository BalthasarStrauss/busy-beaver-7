(* SBC7_1377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_1377_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RF1RE_0LD0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG0RF_0LE---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG0RF_0RG---_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG0RF_0RG---_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG0RF_1LE---_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG0RF_1LE---_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG0RF_1LE---_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1LF_1RF0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LD---_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LD---_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LD---_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LD---_1LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LD---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LD---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1377_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LG---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

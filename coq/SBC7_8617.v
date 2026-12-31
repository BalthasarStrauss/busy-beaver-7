(* SBC7_8617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8617_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RD1RG_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_8617_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE0RD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_8617_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE0RD_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE0RG_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE1RB_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8617_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE1RB_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE1RD_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE1RD_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF0LG_0RD1RD_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1RD_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1RD_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1RD_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8617_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1RG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8617_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF1LB_0RD0LG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

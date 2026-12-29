(* SBC7_7173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA0RF_0RC1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA1RC_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA1RC_0RE0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LC---_0RC0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LC---_0RC0RG_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LC---_0RC0RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LC---_0RC0RG_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LC---_0RC0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LD1LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LE1RD_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1LE0LA_0LD1RE_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1LE0LA_1LD1RE_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LA---_0RC0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LA---_0RC0RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7173_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LA---_0RC0RG_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

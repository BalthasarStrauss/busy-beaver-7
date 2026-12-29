(* SBC7_7174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LA---_0RC0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LD---_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LD---_0RC0RG_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LD0LG_0RC0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LD1LF_0RC0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LD1RF_0RC0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LD1RG_1LE0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LE0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LF---_0RC0RG_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LD---_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LD---_0RC0RG_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LD0RF_0RC1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LE0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LE0RA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7174_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LE1RB_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

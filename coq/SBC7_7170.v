(* SBC7_7170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1RG0LA_0RC0RF_1RD0RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_0RA0LA_0RF0RG_1RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_0RF0LA_0LF0RG_1RA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_0RF0LA_0RC0RG_1LA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_0RF0LA_0RC0RG_1LF1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_0RF0LA_0RC0RG_1RB1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_0RF0LA_0RF0RG_1RA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0LA_0RG0RF_---0RC_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0LA_0RG0RF_---0RC_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0LA_0RG0RF_---0RC_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0LA_0RG0RF_---0RC_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0LA_0RG0RF_---0RC_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0LA_0RG0RF_---0RC_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0RB_0RG0RF_---0RC_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7170_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0RB_0RG0RF_---0RC_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

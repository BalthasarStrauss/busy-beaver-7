(* SBC7_7171.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7171) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0RB_0RG0RF_---0RC_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0RB_1RG0RF_---0RC_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LC0LA_0RF0RG_1LA1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_0RG0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_0RG0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_0RG0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_0RG0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7171_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

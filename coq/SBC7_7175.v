(* SBC7_7175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_0LF---_0LA0RC_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_0RF---_1LC0RC_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_0RF0RC_1LC---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_0RF0RC_1LC---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_1LF---_0LA0RC_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_1LF---_0RA0RC_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_1LF---_1RD0RC_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_1RF---_0LA0RC_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_1RF0RC_0LA---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_1RF0RC_0LA---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_1RF0RC_1LA---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_1RE0LA_0LF0RC_---0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_1RE0LA_1LF0RC_---0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_1RE0LA_1LF0RC_---0RA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7175_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_1RE0LA_1RF---_0LB0RC_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

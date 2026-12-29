(* SBC7_5706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_00 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_0LB1RE_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_01 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_0LB1RE_1RF0RA_0LG0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_02 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_0RE1RE_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_03 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_0RE1RE_1RF0RA_0LG0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_04 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_0RE1RG_0LF0LC_0LB1LF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_05 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LA1RE_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_06 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LA1RE_1RF0RA_1LG0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_07 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LE1RE_0RF0RA_1LG0LF_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_08 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LE1RE_1RF0RA_0LA0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_09 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LE1RE_1RF0RA_0LE0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_10 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LE1RE_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_11 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LE1RE_1RF0RA_0LG0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_12 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LE1RE_1RF0RA_0RD0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_13 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LE1RE_1RF0RA_1LE0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5706_14 : ~halts (TM_from_str "1RB0RD_1RC1RE_1RD---_1LE1RE_1RF0RA_1LF0LG_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

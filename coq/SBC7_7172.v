(* SBC7_7172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7172_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_1RD1RF_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0RE0LA_1LF0RG_0RA1RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0RE0LA_1LF0RG_1RB1RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LA0LA_0RC0RF_1RG0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LA0LA_0RC0RF_1RG0RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LC0LA_0RC0RF_0RG0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LC0LA_0RC0RF_1RG0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LC0LA_0RC0RF_1RG0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LC0LA_0RC0RF_1RG0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7172_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0LE0LE_0LA1LE_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA---_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA0LF_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA0LG_0RC1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7172_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA0RD_0RE0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7_7843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_0RG0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_01 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_02 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_03 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_04 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_05 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_06 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_7843_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LE_1RB0LA_0RB0RF_1LC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_7843_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LE_1RB0LA_0RB0RF_1LC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7843_10 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1RE_1LA0RC_0RC1RF_0RD0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7843_11 : ~halts (TM_from_str "1RB1LC_1RC1RE_0RD0RF_1LA0LC_1LF0RB_0RG1LD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_12 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0LD_1RA1LD_0RB0RF_0RG0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_13 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0LD_1RA1LD_0RB0RF_1RG0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7843_14 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0LD_1RA1LD_0RB0RF_1RG0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

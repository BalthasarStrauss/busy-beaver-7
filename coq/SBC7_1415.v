(* SBC7_1415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RF_1RB0RD_---0LG_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1415_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RF_1RB0RD_---1LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RF_1RB1RD_---0LG_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF---_1LC0RB_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1415_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF0LD_0LA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF0LD_0LA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF0LD_0LG0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF0LD_0LG0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF0RD_0LC0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF0RD_0LC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF0RD_1LA0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF0RD_1LA0RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1415_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF1LD_0LA0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF1RB_0LC0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1415_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_0RF1RD_0LC0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

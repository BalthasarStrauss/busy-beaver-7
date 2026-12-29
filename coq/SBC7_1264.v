(* SBC7_1264.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1264) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1264_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RB_0RG---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1264_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RB_1LF0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1264_02 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RC_0LG0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1264_03 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RD_0RG---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1264_04 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RG_0LF0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1264_05 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RG_0LF0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_1264_06 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_1LC0RD_0RG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_1264_07 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_1LC0RD_0RG---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1264_08 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RG_0RF---_0LC0RB_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1264_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RG_0RF---_0LG0RB_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1264_10 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RG_0RF---_1LC0RB_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1264_11 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RG_0RF0LD_0LA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1264_12 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RG_0RF0LD_0LG0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1264_13 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RG_0RF0RD_0LC0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1264_14 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RG_0RF0RD_0LC0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

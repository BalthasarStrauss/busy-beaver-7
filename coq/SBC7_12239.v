(* SBC7_12239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12239_00 : ~halts (TM_from_str "1RB1RG_0LC1RE_---1LD_1RB1LF_1RA0LB_0LA1LD_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12239_01 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LA0LD_1RE0RF_1LB1RA_1LB---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12239_02 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LA0LD_1RE0RF_1RA---_1LB1RA_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12239_03 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LA0LD_1RE0RF_1RA---_1LB1RA_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12239_04 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LA0LD_1RE0RF_1RA---_1LB1RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12239_05 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LA0LD_1RE0RF_1RA---_1LB1RA_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_06 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA0LB_1RF0RG_0RD---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_07 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LB0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_08 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LB0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_09 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LB0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_10 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LC0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_11 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_12 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LC0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_13 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LE0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12239_14 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LE0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

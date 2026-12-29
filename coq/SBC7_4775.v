(* SBC7_4775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4775_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LG_0RF0RG_0LD---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4775_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LG_0RF0RG_0LD---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4775_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LG_1LB0RF_0RA0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4775_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LG_1LB0RF_1LG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4775_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LG_1LB0RF_1LG0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4775_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LG_1LF0RG_0LD---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4775_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0RE_0LA0RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4775_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0RE_0LA0RF_1RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4775_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1LF_0LA0RG_0RB---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4775_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1LF_0LA0RG_0RB---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4775_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1LF_0LA0RG_0RB---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4775_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1RB_0LA0RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4775_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1RB_0RF0RG_0LD---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4775_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1RB_0RF0RG_0LD---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4775_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1RB_1RF0RG_1LE---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

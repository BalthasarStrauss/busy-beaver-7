(* SBC7_5059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_0RF1RA_1LG---_1RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_1LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_1RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0RG---_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_1LC---_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5059_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_1LC---_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7_1585.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1585) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1585_00 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RD_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1585_01 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RD_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1585_02 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RD_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1585_03 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RD_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1585_04 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1585_05 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_0LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1585_06 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1585_07 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1585_08 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1585_09 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1585_10 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1585_11 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1585_12 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA1RF_0LD0RG_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1585_13 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA1RF_0RA0RG_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1585_14 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RE0RF_1RF1RG_0LE1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

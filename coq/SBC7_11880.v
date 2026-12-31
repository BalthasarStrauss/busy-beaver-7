(* SBC7_11880.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11880) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_00 : ~halts (TM_from_str "1RB1RF_0LC0LC_0LD1LC_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_01 : ~halts (TM_from_str "1RB1RF_0LC0LC_0LD1LC_1RE1RA_1RA---_0LD0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_02 : ~halts (TM_from_str "1RB1RF_0LC0LC_0LD1LC_1RE1RA_1RA---_0RB0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_03 : ~halts (TM_from_str "1RB1RF_0LC0LC_0LD1LC_1RE1RA_1RA---_1RB0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_04 : ~halts (TM_from_str "1RB1RF_0LC0LC_0LD1LC_1RE1RB_1RA0LF_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_05 : ~halts (TM_from_str "1RB1RF_0LC0LC_0LD1LC_1RE1RB_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_06 : ~halts (TM_from_str "1RB1RF_0LC0LC_1LD1LC_1RE1RB_1LF1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_07 : ~halts (TM_from_str "1RB1RF_0LC0LC_1LD1LC_1RE1RB_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_08 : ~halts (TM_from_str "1RB1RF_0LC0LC_1LD1LC_1RE1RB_1RC1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_09 : ~halts (TM_from_str "1RB1RF_0LC0LC_1RE1LD_0LC1LD_1RA0LF_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_10 : ~halts (TM_from_str "1RB1RF_0LC0LC_1RE1LD_0LC1LD_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_11 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LD1LC_1RE1LC_1RA0LF_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_12 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LD1LC_1RE1LC_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_13 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LD1LC_1RE1RB_1RA0LF_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11880_14 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LD1LC_1RE1RB_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7_11898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_00 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1LC_1RA---_0RA0RG_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_01 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1LC_1RA---_0RA0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_02 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1LC_1RA---_0RA0RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_03 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1RB_1RA---_0RA0RG_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_04 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1RB_1RA---_0RA0RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_05 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1RB_1RA---_0RA0RG_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_06 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1RB_1RA---_0RA0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_07 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1RB_1RA---_0RA0RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_08 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1RG_1RA---_0RA0RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11898_09 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1RG_1RA---_1LD0RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11898_10 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE0LF_0RF0LF_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11898_11 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE0LF_0RF1LB_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11898_12 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE0LF_0RF1LB_0RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11898_13 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE0LF_0RF1RC_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11898_14 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE1LB_0RF0LF_0RA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

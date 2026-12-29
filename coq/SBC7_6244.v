(* SBC7_6244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_0RE1LB_1LA0RA_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1LB1LB_---0RA_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1LB1LB_---0RA_1RA1RG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1LB1LB_0RE0RA_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1LB1LB_0RG0RA_1RA1RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1LB1LB_1RG0RA_1RA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1RD1LB_---0RA_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1RD1LB_---0RA_1RA1RG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_08 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1RD1LB_0RE0RA_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_09 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1RD1LB_0RG0RA_1RA1RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_10 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1RD1LB_1RA0RA_0LG1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_11 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1RD1LB_1RG0RA_1RA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6244_12 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_1RE1LB_1RD0RA_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6244_13 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RF0LD_0LE1RG_1LC0RB_0LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6244_14 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RF0LD_0LE1RG_1LC0RE_0LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

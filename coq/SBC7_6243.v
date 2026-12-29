(* SBC7_6243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6243_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1LB1LB_0RE0RA_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1LB1LB_0RG0RA_1RA1RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6243_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1LB1LB_1RG0RA_1RA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1RD1LB_---0RA_1RA1RG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1RD1LB_0RE0RA_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1RD1LB_1RA0RA_0LG1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0LD_1RD1LB_1RG0RA_1RA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_0RE1LB_1RG0RA_1RA1RD_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6243_08 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1LA1LB_1RA1RE_0RE0LG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_09 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1LB1LB_---0RA_1RA1RG_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_10 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1LB1LB_---0RA_1RA1RG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_11 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1RD1LB_---0RA_1RA1RG_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_12 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LA_1RD1LB_---0RA_1RA1RG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6243_13 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RB_1RF0LC_1LB1RG_0RE---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6243_14 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1RD_0RE1LB_1LA0RA_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

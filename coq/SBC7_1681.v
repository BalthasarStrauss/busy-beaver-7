(* SBC7_1681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0LB_1RG0RF_0RB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1681_01 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_0RF0RE_0LA1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_02 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_0RF0RE_0LF1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_03 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_0RF0RE_1LA1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_0RF0RE_1LE1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_0RF0RE_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_1LF0RF_0RB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1681_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_1RF0RE_1RD1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1681_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_1RF0RE_1RG1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB1LD_1LF0RF_0RB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_10 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB1LD_1RG0RF_0RB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_11 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB1LG_1LF0RF_0RB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1681_12 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_1RC0LB_1RG0RF_0LG---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1681_13 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_1RC0LB_1RG0RF_0RB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1681_14 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1RD_0LB1LD_1RG0RF_0RB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

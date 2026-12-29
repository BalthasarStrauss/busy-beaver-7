(* SBC7_4841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LG_0RF0LB_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_01 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LG_0RF0LB_1RA0RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_02 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LG_0RF0LB_1RA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_03 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LG_0RF0LB_1RA1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_04 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LG_0RF0RF_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_05 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LG_1LB0RF_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_06 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1LG_1LB0RF_1RA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_07 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1RF_0RG0RC_---1LE_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1RF_0RG0RC_---1LE_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1RG_0RF0LB_1RA1RG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4841_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0LG0RF_1RA---_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4841_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RD0LF_0RG1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4841_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RD0RF_0RG---_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RD0RF_0RG---_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4841_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_1RC0LB_0RD0RF_0RG---_0LG1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

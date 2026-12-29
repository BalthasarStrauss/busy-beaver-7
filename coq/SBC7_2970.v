(* SBC7_2970.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2970) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2970_00 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0LD_1LB1RE_0RC0RF_1RE0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2970_01 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0LD_1LB1RE_0RC0RF_1RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2970_02 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_0RE1RG_0LF---_1LB0RB_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2970_03 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_0RE1RG_0LF---_1RE1LB_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2970_04 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0LF0RF_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2970_05 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0LF0RG_0RA1RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2970_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0LG---_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2970_07 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0RG---_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2970_08 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0RG---_0LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2970_09 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0RG---_0LG1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2970_10 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0RG---_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2970_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0RG---_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2970_12 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0RG---_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2970_13 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0RG---_1LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2970_14 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0RG---_1LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

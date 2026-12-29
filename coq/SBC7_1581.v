(* SBC7_1581.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1581) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1581_00 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD---_1RE1LD_1RA1RF_1RG0RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1581_01 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD0RG_1RE1LD_0RA1RF_0LC0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1581_02 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD0RG_1RE1LD_0RA1RF_1LC0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1581_03 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD1RF_0RE1LD_1RG1LB_---0RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1581_04 : ~halts (TM_from_str "1RB0LB_1LA1RC_0RD---_1RE1LD_1RG1RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1581_05 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD---_1RE1LD_1RG0RF_0LC0LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1581_06 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD---_1RE1LD_1RG1RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=011 d1a=011 *)
Lemma sbc7_1581_07 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD0RE_1LA1LD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1581_08 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1LC_1RE1LC_1RG1RF_---0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=101 d1a=101 *)
Lemma sbc7_1581_09 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1LC_1RE1RB_1RG0RF_---1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=101 d1a=101 *)
Lemma sbc7_1581_10 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1LC_1RE1RB_1RG1RF_---0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=101 d1a=101 *)
Lemma sbc7_1581_11 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1LC_1RE1RC_1RG1RF_---0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1581_12 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1RA_1RE1LC_1RG0RF_---1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1581_13 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1RA_1RE1LC_1RG1RF_---0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1581_14 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD---_1RG1RE_0LF1RG_1RD1LF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

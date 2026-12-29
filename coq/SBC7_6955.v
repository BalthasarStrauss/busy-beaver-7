(* SBC7_6955.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6955) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6955_00 : ~halts (TM_from_str "1RB1LA_0LC1RF_0LD0RC_1LE---_1RA0LC_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6955_01 : ~halts (TM_from_str "1RB1LA_0LC1RF_0LD1RC_---1LE_1RA0LC_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6955_02 : ~halts (TM_from_str "1RB1LA_0LC1RF_0LD1RC_---1LE_1RA0LD_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6955_03 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RA1LD_0LE0LG_1RC0RD_1RD0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6955_04 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RA1LD_0LE0LG_1RC1RC_1RD0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6955_05 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RA1LD_0LE0LG_1RD1RC_1RD0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6955_06 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RE0LD_0RB1LC_1RA---_1RC0RG_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6955_07 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RE0LD_0RB1LC_1RA---_1RC0RG_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6955_08 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RE0LD_1RE1LC_1RA---_1RC0RG_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6955_09 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RE1LD_1RC0LC_1RA---_1RD0RG_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6955_10 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RG0LD_1RE0LF_1LF0RG_0RD0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6955_11 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RG0LD_1RE1RE_1LF0RG_0RD0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6955_12 : ~halts (TM_from_str "1RB1LA_0LC1RG_0LA0RD_1RE0RB_1RF---_1LA0RD_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6955_13 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LD0RC_1RE1RG_1RA0LF_---1LE_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6955_14 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LF1RD_1RE---_1RF0RD_1RC0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

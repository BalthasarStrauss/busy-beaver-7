(* SBC7_7761.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7761) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7761_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0RF_1RE1LD_1LD1RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_7761_01 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LF_1RE1RD_1RB1RF_1RD0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7761_02 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_0LC1RE_---1LF_1RB1LF_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7761_03 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_0LC1RE_0RF1LE_---1LA_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7761_04 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_0LC1RE_1RF1LE_---0LG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7761_05 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_0LC1RE_1RF1LE_---1RG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7761_06 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1LC1RE_---1LF_1RB1LF_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7761_07 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1LC1RE_0RF1LE_---1LA_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7761_08 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1LC1RE_1RF1LE_---0LG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7761_09 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1LC1RE_1RF1LE_---1RG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7761_10 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1RE1LD_0RF1RF_1RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7761_11 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1RE1LD_1LD1RF_1RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7761_12 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0RF_1RE1LD_1LD1RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7761_13 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD1LE_1LF0LE_1RB1LD_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7761_14 : ~halts (TM_from_str "1RB1LC_1LB0LC_1RD0LA_0RE0LB_0LA1RF_0RG---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

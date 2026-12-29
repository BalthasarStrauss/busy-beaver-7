(* SBC7_6843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6843_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LC_1RE1LC_1RD1RF_0RA0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6843_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LC_1RE1LC_1RE1RF_0RA0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6843_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LC_1RE1LC_1RE1RF_0RA0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6843_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LE_1LA1LB_1RF1LE_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6843_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LG_0LE1LD_1RF1RA_1RE---_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6843_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_---1LE_0LF1LE_1RB1RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6843_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_---1LE_0LF1LE_1RB1RA_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6843_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_---1LE_0LF1LE_1RB1RF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6843_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_0LE1LD_0RF1RA_0LA---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6843_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_0LE1LD_1RF1RA_1RC---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6843_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_0LE1LD_1RF1RA_1RC---_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6843_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RD_0RE1LB_0LF---_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6843_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RD_1RE1LB_1LF---_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6843_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RD_1RE1LB_1RF---_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6843_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RE_0LE1LD_0RF1RA_1LB---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7_11164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11164_00 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RG0LD_1LA1LC_1RF---_1LC1RC_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11164_01 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RG0LD_1LA1LC_1RF---_1RC1RC_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11164_02 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LA0LD_1LA1LD_1RC1RF_0RB0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11164_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1LA1LC_0RF0RG_1RB1RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11164_04 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1LA1LC_0RF0RG_1RB1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11164_05 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1LB1RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11164_06 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1RF0LF_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11164_07 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1RF0RG_0RA1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11164_08 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1RF1RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11164_09 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1RF1RG_0LE1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11164_10 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LF_1RF1RG_0RA1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11164_11 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LG_1LB1RF_0RA0RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11164_12 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LG_1LB1RF_0RA1LC_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11164_13 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LG_1RF0LB_0RA1LC_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11164_14 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LG_1RF0LF_0RA1LC_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

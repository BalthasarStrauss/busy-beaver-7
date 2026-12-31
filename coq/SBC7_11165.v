(* SBC7_11165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11165_00 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LG_1RF0LG_0RA1LC_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11165_01 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LG_1RF1RD_0RA1LC_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11165_02 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LG_1RF1RF_0RA1LC_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11165_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA1LB_1RF0LF_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11165_04 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA1LG_1RF0LB_0RA1LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11165_05 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA1LG_1RF0LF_0RA1LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11165_06 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1LA1LC_1RF0RA_0LE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11165_07 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1LA1LC_1RF0RC_0LE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11165_08 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1LA1LD_1RC1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11165_09 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1LA1LF_0RA0RG_1RA0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11165_10 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1LA1LF_0RA0RG_1RA0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11165_11 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RF0LD_1LA1LC_0RF0LD_0LG1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11165_12 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RF0LD_1LA1LC_0RF0RA_0LG1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11165_13 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RF0LD_1LA1LC_0RF0RA_0LG1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11165_14 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RF0LD_1LA1LC_0RF0RA_1RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

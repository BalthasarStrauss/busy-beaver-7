(* SBC7_6057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6057_00 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD---_1RE1LB_1LF1RG_1RD1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6057_01 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_0RF0RB_0LG1LG_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6057_02 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_0RF0RB_0LG1LG_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6057_03 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_1LB0RB_0LG1LE_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6057_04 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_1LB0RB_0LG1LE_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6057_05 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_1LB0RB_0LG1LG_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6057_06 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RA_0LE---_1LB0RB_0LG1LG_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6057_07 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LA_1LE1RB_0LB0RF_0RD1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6057_08 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LA_1LE1RB_0LB0RG_0RD1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6057_09 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LE_0LE---_1LB0RG_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6057_10 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LC0LD_0LE1LD_1RF1RB_1RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6057_11 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD---_1LA0RE_0RG0LC_0RD1RE_1LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6057_12 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD---_1RA1LA_1RD0RD_1LG0LF_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6057_13 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD---_1RA1LA_1RD0RD_1RE0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6057_14 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD---_1RG0LE_0RG1RA_---1LD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

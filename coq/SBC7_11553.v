(* SBC7_11553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11553_00 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA0LC_1RF0RF_1LG0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11553_01 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA0LC_1RF0RG_0RA0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11553_02 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA0LC_1RF0RG_0RA0RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11553_03 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA0LC_1RF0RG_0RA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11553_04 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA1LB_0RA0RF_1RG0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11553_05 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA1LB_0RA0RF_1RG0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11553_06 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA1LB_0RA0RF_1RG0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11553_07 : ~halts (TM_from_str "1RB1RE_0LC1RE_0RC1LD_0LE0LC_1RF0RG_1RB0RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11553_08 : ~halts (TM_from_str "1RB1RE_0LC1RE_0RC1LD_0LE0LC_1RF1RG_1RB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_11553_09 : ~halts (TM_from_str "1RB1RE_0LC1RE_1LD0RB_1RA1LB_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11553_10 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RA1LD_0LE0LC_1RF0RG_1RB0RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11553_11 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RA1LD_0LE0LC_1RF1RG_1RB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11553_12 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RD1LB_0RA---_0RF0LC_1LG0RD_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11553_13 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RD1LB_0RA---_0RF0LG_1RC0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11553_14 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RD1LB_0RA---_0RF0LG_1RC0RD_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

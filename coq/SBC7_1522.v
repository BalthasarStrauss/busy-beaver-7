(* SBC7_1522.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1522) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_00 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LF_0RD1RG_0RG---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_01 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LF_0RF1RG_1RC0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_02 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LF_1RF0RG_1RA1LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_03 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LG_0RF0LD_0LA0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_04 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LG_0RF0LD_0LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_05 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LG_0RF1RB_0LC0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1522_06 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LG_0RF1RB_0LC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_07 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LG_0RF1RG_0LC0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1522_08 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LG_0RF1RG_0LC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1522_09 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LG_1RF---_1RA1LB_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1522_10 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RA_0RF---_1LF0RG_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_11 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RA_0RF---_1LG0RB_1LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_12 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RA_0RF---_1LG0RB_1RG1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1522_13 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RA_0RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1522_14 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RA_0RF0RG_0LA0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

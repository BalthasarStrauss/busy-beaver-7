(* SBC7_4001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4001_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1RB_1RE---_1LA0RG_1LA0LF_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4001_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1RB_1RE---_1LF0RG_1LA0LF_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4001_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1RB_1RE---_1LF0RG_1LA0LF_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4001_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1RB_1RE---_1LF0RG_1LA0LF_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4001_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1RB_1RE---_1LF0RG_1LA0LF_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4001_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1RB_1RE0LF_1RF0RG_1LA1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4001_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_---0RE_1RA0RG_0LA0RB_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4001_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_0RB0RE_1RA0LD_0LA0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4001_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_0RB0RE_1RA0LD_0LA1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4001_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_0RB0RE_1RA0RG_0LA1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4001_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_0RB0RE_1RA0RG_0LA1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4001_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_0RB0RE_1RA1LC_0LA0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4001_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_0RB0RE_1RA1LC_0LA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4001_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_0RF0RE_1RD0RG_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4001_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_1RB0RE_1RD0RG_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

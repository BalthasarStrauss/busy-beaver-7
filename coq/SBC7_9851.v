(* SBC7_9851.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9851) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9851_00 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1RD_1LC0RE_1LF0RB_0LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9851_01 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1RD_1LC0RE_1LF0RB_0LA1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9851_02 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1RD_1LE---_1RC0RF_0RB1RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat F G C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_9851_03 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD---_1LD1RE_1LD1RA_0LG0RB_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_9851_04 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD---_1LD1RE_1RA0LD_0LG0RB_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_9851_05 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD---_1LD1RE_1RA1RA_0LG0RB_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=100100 d1a=1 *)
Lemma sbc7_9851_06 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0LE_1RE0RG_0LA---_1LB0LA_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9851_07 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1LE1RA_0RA---_0LG0LE_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9851_08 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1LE1RA_0RA---_0LG0LE_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9851_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA0LA_0LE0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9851_10 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA0LA_0LE0RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9851_11 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA0LA_0LE0RB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9851_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA0LA_0LE1LA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9851_13 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA0LA_0LE1LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9851_14 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA0LA_0LE1LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

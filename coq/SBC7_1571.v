(* SBC7_1571.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1571) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_00 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RD_0RF1RF_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_01 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RD_0RF1RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_02 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RE_0RF0LA_0LA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_03 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RE_0RF1RB_0LC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_04 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RF_0LD0RD_0RG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_1571_05 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RF_0RD1RB_0RG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_06 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RF_0RF0LA_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_07 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RF_0RF0LB_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_08 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RF_0RF0LD_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_09 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RF_0RF0RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_10 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RF_0RF1RD_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_11 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RF_0RF1RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1571_12 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA1RG_0RF0LD_0LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1571_13 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LE1RA_0RF1LD_0LA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1571_14 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LE1RB_0RF1LD_0LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

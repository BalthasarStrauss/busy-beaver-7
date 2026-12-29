(* SBC7_3510.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3510) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3510_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_0LB1RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3510_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_0RD0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3510_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_0RD0LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3510_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_0RD1LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3510_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1LB0LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3510_05 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1LB1RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3510_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1LB1RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3510_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1LB1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3510_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1RE0LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3510_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1RE0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3510_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1RE0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3510_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1RE0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_3510_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1RE0RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3510_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1RE0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3510_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC1LD_1RE1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7_3327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3327_00 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA---_0RC1RD_1RG1RE_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3327_01 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0LA_0RC0LD_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3327_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0LA_1RC1RD_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3327_03 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RB_0RC0LE_1RG---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3327_04 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RB_0RC1RD_1RG---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3327_05 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RD_0RC0LD_0RG---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3327_06 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RF_0RC1LD_1RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3327_07 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RG_0RC0LB_0RD0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3327_08 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RG_0RC0LB_0RD0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3327_09 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RG_0RC0LB_0RD1RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3327_10 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RG_0RC0LE_0RD0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3327_11 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RG_0RC0LE_0RD0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3327_12 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RG_0RC0LE_0RD1RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3327_13 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RG_0RC1LD_0RD0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3327_14 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0RG_0RC1LD_0RD1RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

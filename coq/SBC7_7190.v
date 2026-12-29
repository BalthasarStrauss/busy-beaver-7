(* SBC7_7190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7190_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LC1RD_---1LE_1RA0LD_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7190_01 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD---_1RA0LE_---1LD_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7190_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD---_1RA0LE_0LC0RE_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7190_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0LC_1RA1LE_---0RC_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_7190_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RA_1LE0LD_1LB1LG_0LC0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0LA_1RE0RD_1RB1RG_0RC0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7190_05 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RE_1RA0LC_0LC---_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7190_06 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RE_1RA1LC_---0LC_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7190_07 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD---_0LD1LE_1RA0LD_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7190_08 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LD_1LC1RE_0LA---_1RG0RB_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7190_09 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_0LC---_1LC1LA_1RG0RB_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7190_10 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LC---_0LC1LA_0RG0RB_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7190_11 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LC---_1LC1LA_1RG0RB_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7190_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LC0RG_0LD0LA_0RB0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7190_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LC0RG_0LD0LA_0RB0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7190_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LC0RG_0LD0LA_1LA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

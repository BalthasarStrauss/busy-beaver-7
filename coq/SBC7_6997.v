(* SBC7_6997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6997_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE1LF_1LD1RG_1RA0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6997_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD1RG_1LE1RF_0LD1LE_1LA0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6997_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD1RG_1LE1RF_0LD1LE_1RA0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LB_0RE0RB_0LF---_1LG1RD_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_04 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LB_0RE0RB_0LF---_1LG1RF_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_05 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RD_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_06 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RD_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_07 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RD_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_08 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RF_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RF_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_10 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RF_1LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_11 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RF_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6997_12 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RG_1LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6997_13 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RG_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6997_14 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RA_1RE1RE_0LF0RB_1LA0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

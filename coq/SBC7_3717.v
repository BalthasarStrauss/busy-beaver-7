(* SBC7_3717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RF_1RE0RG_1LA0RB_0LE0RC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RF_1RE1RG_1LA0RB_0LE0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RF_1RE1RG_1LA0RD_1RE0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RF_1RE1RG_1LA1LA_1RC0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE0LE_1LA0RF_0LE---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE0LE_1LA0RF_1LC---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE0LE_1LA0RF_1RC---_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE0LE_1RF1LA_0LE---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE0LF_0LD1LA_1LA---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE0LF_1LD1LA_1LA---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_10 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE1LF_0LD1LA_1RA---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE1LF_1LD1LA_1RA---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3717_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LB1RD_1RE0RC_0RF0LG_1LG---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3717_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD1RF_0LB1LA_1LC---_0LA0RG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3717_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD1RF_0RC1LA_1LC---_0LA0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

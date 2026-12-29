(* SBC7_6817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6817_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LE_0RD0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6817_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LE_1LC0RA_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6817_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LE_1LC0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6817_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_0LB0RA_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6817_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_0LB0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_6817_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_0RA0RA_0RD0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6817_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_0RA0RA_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6817_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_0RA0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6817_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_0RD0RA_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6817_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_0RD0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6817_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_0RG0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6817_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_1LC0RA_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6817_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_1LC0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6817_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_1LD0RA_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6817_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LB0LF_1LD0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

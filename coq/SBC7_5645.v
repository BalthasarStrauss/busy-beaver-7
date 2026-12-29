(* SBC7_5645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5645_00 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LF_0RC0RF_1RD0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5645_01 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LG_0RC0RF_1LA1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5645_02 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LG_0RC0RF_1RD---_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5645_03 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LG_0RC0RF_1RD---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5645_04 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LG_0RC0RF_1RD---_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5645_05 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LG_0RC0RF_1RD---_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5645_06 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LG_0RC0RF_1RD0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5645_07 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LG_0RC0RF_1RD0RD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_5645_08 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1RD_0RC0RF_1RD0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_5645_09 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1RD_0RC0RF_1RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_5645_10 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1RD_0RC1RF_1LA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_5645_11 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1RD_0RC1RF_1LA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5645_12 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1RG_0RC0RF_1RD0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_5645_13 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1RG_0RC0RF_1RD1LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5645_14 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RE0LD_0RE0RB_0LB0RF_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

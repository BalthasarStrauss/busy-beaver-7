(* SBC7_1610.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1610) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1610_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA0RG_1RB1RC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1610_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RF_0LA1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1610_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RF_0LD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1610_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RF_1RB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1610_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RG_0RA1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1610_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RG_0RA1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1610_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RG_0RA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1610_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RG_0RG1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1610_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RG_1RB1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1610_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RG_1RB1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1610_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA1RG_1RB1RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1610_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0RF_1RD---_1RG0LD_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1610_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA0RG_0RA1RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_1610_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA1RG_0RA1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1610_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA1RG_0RA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

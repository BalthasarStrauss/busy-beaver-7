(* SBC7_11878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11878_00 : ~halts (TM_from_str "1RB1RF_0LC0LB_0LD1LC_1RE0RA_1RA1RA_1RG0RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11878_01 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RA1LD_0LE1LD_1RC0RA_1RG0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_02 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC0LE_0RA---_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_03 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC0LE_0RA---_1LA0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_04 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC0RE_0RA1LA_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_05 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC0RF_0RA---_0RG1LA_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11878_06 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC1LD_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_07 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC1LE_0RA---_0RG0LB_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_08 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC1LF_0RA1LA_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_09 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC1RB_0RA---_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_10 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC1RB_0RA---_1LA0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11878_11 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_0LC1RF_0RA---_0RG0LB_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11878_12 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_1LE0LG_1RA1LE_0RB0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11878_13 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_1LE1LG_1RA1LE_0RB0RA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11878_14 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RE1LD_1LE1LG_1RA1LE_0RB0RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7_10837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10837_00 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_0RF0RE_0RA1LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10837_01 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF---_0RA0LG_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10837_02 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF---_0RA0RG_1LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10837_03 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF---_0RA1LG_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10837_04 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF---_0RA1LG_1RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_10837_05 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF---_0RA1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_10837_06 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF---_0RA1RG_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10837_07 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF0RE_0RA1LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_10837_08 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF0RE_0RA1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10837_09 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LF_1RF0RG_0RA1LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10837_10 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LG_0LF---_0RG1RF_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10837_11 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LG_0RF---_0RA0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10837_12 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LG_0RF---_0RA0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10837_13 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LG_0RF---_0RA0RE_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10837_14 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LG_0RF---_0RA0RE_0RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

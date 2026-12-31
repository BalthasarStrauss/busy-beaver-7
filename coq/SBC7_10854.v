(* SBC7_10854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_00 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1RG_0RF---_0RA0RE_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_01 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1RG_0RF---_0RA0RE_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_02 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1RG_0RF---_0RA0RE_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_03 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1RG_0RF---_0RA0RE_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_04 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1RG_0RF---_0RA0RE_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_05 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1RG_0RF---_0RA0RE_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_06 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1RG_0RF---_0RA0RE_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_07 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB1RG_0RF---_0RA0RE_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_08 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0RE0LG_0RG1LF_0LB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_09 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0RE1RB_0RG1LF_0LB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010010 d1a=- *)
Lemma sbc7_10854_10 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_1LB0LC_0RA1RF_0RF0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RD_1LE1RD_1RB0RC_0LA1LF_0LF0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010010 d1a=- *)
Lemma sbc7_10854_11 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_1LB0LC_0RA1RF_0RG---_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RD_1LE1RD_1RB0RC_0LA1LF_0LG---_1LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010010 d1a=- *)
Lemma sbc7_10854_12 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_1LB0LC_0RA1RF_0RG0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RD_1LE1RD_1RB0RC_0LA1LF_0LG0RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_13 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_1LB0LF_0RF0RE_0RA0LG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10854_14 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_1LB0LF_0RF0RE_0RA0RG_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

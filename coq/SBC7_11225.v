(* SBC7_11225.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11225) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11225_00 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0RD_0RB1LF_0RF---_1RG0LB_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11225_01 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0RD_1LA0LF_1LC0RC_0LG1LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_1RA0LD_1RA0RF_1RC0LC_0RG1RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11225_02 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA1RC_---1LE_1RF0LC_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11225_03 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA1RC_0LC1LE_1RF0LB_0RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11225_04 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LE1RD_1LE---_1RF0LB_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11225_05 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LE1RD_1LE---_1RF0LB_0RG0RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11225_06 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LE1RD_1LE---_1RF0LB_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11225_07 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LE1RD_1LE---_1RF0LB_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11225_08 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RE1LD_0LC0RG_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11225_09 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RE1LD_0LC0RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11225_10 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RE1LD_0LC1LE_0RF---_1RA1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11225_11 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RE1LD_0LC1LE_0RF---_1RA1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11225_12 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RE1LD_0LC1LG_0RF0LA_1RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11225_13 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RE1LD_0LC1RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11225_14 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RE1LD_1LA0RF_0RG1LC_0RB0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

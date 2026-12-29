(* SBC7_1334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_1334_00 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RB_0LE1LB_1LB1LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LB_0RE1RB_1RB1RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_1334_01 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RB_0LE1LB_1LB1LF_1LG---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LB_0RE1RB_1RB1RF_1RG---_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1334_02 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD1RG_0RC0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1334_03 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD1RG_0RC0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1334_04 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD1RG_0RC0LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1334_05 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD---_1LA0LG_1RF1RC_0RG0RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1334_06 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD---_1LA0LE_1LC1RF_1RG0RB_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1334_07 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD---_1LA0LG_1LC1RF_0RD0RB_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1334_08 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD0LG_1LA0LF_1LC1RF_0RD0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1334_09 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD0RF_1LA---_0LC1RF_1RB0RG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1334_10 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC1RF_0RG---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1334_11 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RF_0LC---_0RG1RF_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1334_12 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RD_0LF0RG_1LE1LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1334_13 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RB_1LA1RA_0LC1RF_0LD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1334_14 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RB_1LA1RA_0LC1RF_1RB0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

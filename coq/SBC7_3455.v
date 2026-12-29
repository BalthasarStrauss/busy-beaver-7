(* SBC7_3455.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3455) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3455_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RB_0RE0RA_1LD0LF_1LA1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3455_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RC_1LA0LF_1LD1LG_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LC_1RA0RF_1RD1RG_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3455_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RC_1LA0LF_1LD1LG_0LA0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LC_1RA0RF_1RD1RG_0RA0LF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_3455_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_1LE1LF_0LB1LE_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_1RE1RF_0RB1RE_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3455_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RG_0LA---_1LA1RE_1RC0RB_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3455_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RG_0LA---_1LA1RE_1RC0RB_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3455_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RG_0LA---_1LA1RE_1RC0RB_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3455_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RG_1LA0LF_1LD1LF_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LG_1RA0RF_1RD1RF_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3455_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RG_1LA0LF_1LD1LF_0LA0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LG_1RA0RF_1RD1RF_0RA0LF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3455_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RG_1LA0LF_1LD1RG_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LG_1RA0RF_1RD1LG_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3455_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RA_0LA0RE_0RF0LB_1LD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3455_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RA_0LA0RE_0RF0LE_1LD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3455_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RA_0LA0RE_0RF1RD_1LD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3455_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RA_0LA0RE_1RF1LD_1LD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3455_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RA_0LA1RE_0RF0LB_1LD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

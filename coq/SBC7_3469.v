(* SBC7_3469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3469_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RB_1RE1RA_0LF0LB_1RB1LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3469_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RB_1RE1RA_0LF0LB_1RB1LA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3469_02 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RB_1RE1RF_0LF0LB_1RB1LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3469_03 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RB_1RE1RF_0LF0LB_1RB1LA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3469_04 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LA0LF_1LD1LB_0LA0RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LC_1RA0RF_1RD1RB_0RA0LD_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3469_05 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LA0LF_1LD1LB_0LA0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LC_1RA0RF_1RD1RB_0RA0LF_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3469_06 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LA0LF_1LD1LB_0LA0RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LC_1RA0RF_1RD1RB_0RA0LF_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3469_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LA0LF_1LD1LB_0LA1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LC_1RA0RF_1RD1RB_0RA1LB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3469_08 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LA0LF_1LD1LB_0LA1RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LC_1RA0RF_1RD1RB_0RA1LB_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3469_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LA0LF_1LD1LF_0LA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LC_1RA0RF_1RD1RF_0RA0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3469_10 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LA0LF_1LD1LF_0LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LC_1RA0RF_1RD1RF_0RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3469_11 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RG_0RE0RA_1LD0LF_1LA---_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_3469_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RG_1LE1LG_0LB1LF_0LB---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LG_1RE1RG_0RB1RF_0RB---_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3469_13 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1LA_1RE0RD_1LF0RC_0LB0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3469_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_0LA0RE_0RF0LE_1LD---_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

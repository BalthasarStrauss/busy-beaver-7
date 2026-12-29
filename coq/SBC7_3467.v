(* SBC7_3467.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3467) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1LD_1RB0LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1LD_1RE1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_02 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1RD_0RD0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_03 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1RD_1RB0LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_04 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1RD_1RB0LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_05 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1RD_1RB1RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_06 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RB_0RC1RD_1RB1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3467_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA0RE_0RC0LB_1RB1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3467_08 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LA1RB_0RC0LC_0RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LE0RB_1RB1LD_0RD1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_10 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LE0RB_1RC1LB_0RD1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_11 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LE0RB_1RC1RE_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3467_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RF_0LE0RB_1RC1RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3467_13 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0LG_0LA1RD_1RF0RA_1LF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0RG_0RA1LD_1LF0LA_1RF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3467_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RA_1LA0LF_1LD1LB_0LA0RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LA_1RA0RF_1RD1RB_0RA0LF_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

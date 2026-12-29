(* SBC7_3454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC0LE_0LA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LD_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LD_0LA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LD_0RE---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LF_0LA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LF_0LA---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1RD_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1RD_0LA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1RD_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1RF_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1RF_0LA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1RF_0LA---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3454_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1RF_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3454_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD---_1LA0LF_1LD0RA_0LA1RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD---_1RA0RF_1RD0LA_0RA1LG_0LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3454_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0LG_1LA0LF_1LD1LG_0LA0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0RG_1RA0RF_1RD1RG_0RA0LF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

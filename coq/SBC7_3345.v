(* SBC7_3345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_00 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC0LB_0RG0RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3345_01 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC0LB_0RG0RD_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_02 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC0LE_0RG0RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3345_03 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC0LE_0RG0RD_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_04 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC0LE_0RG1RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3345_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC1LD_0RG0RD_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC1LD_0RG1RE_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3345_07 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC1LD_0RG1RE_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_08 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC1RD_0RG0RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3345_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC1RD_0RG0RD_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC1RD_0RG1RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA---_0RC1RD_0RG1RE_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3345_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0LG_1LC0RA_0LE1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0RG_1RC0LA_0RE1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RB_0RC0LB_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3345_14 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RB_0RC0LE_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

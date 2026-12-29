(* SBC7_4554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4554_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4554_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF1RF_0LA---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4554_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF1RF_0LA---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1LB0LA_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1RB0RA_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1RB0LA_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1LB0RA_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RA0LE_1LA1LF_1RC---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LA0RE_1RA1RF_1LC---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RA0LE_1LG1LF_0RB---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LA0RE_1RG1RF_0LB---_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RA0LE_1LG1LF_1RC---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LA0RE_1RG1RF_1LC---_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RB0LE_1LA0LF_0RC---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LB0RE_1RA0RF_0LC---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RB0LE_1LA0LF_1RD---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LB0RE_1RA0RF_1LD---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RB0LE_1LA1LF_0RB---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LB0RE_1RA1RF_0LB---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RB0LE_1LA1LF_1LG---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LB0RE_1RA1RF_1RG---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RB0LE_1LA1LF_1RC---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LB0RE_1RA1RF_1LC---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RC0LE_1LA1LF_1LC---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LC0RE_1RA1RF_1RC---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4554_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RC0LE_1LA1LF_1LG---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LC0RE_1RA1RF_1RG---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

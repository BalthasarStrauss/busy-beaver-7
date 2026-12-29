(* SBC7_3375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3375_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RE_0LA1LG_1LF0RA_1LA0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LE_0RA1RG_1RF0LA_1RA0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3375_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RF_1LA0RC_1LD0RA_0LG---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LF_1RA0LC_1RD0LA_0RG---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_3375_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_0LA---_1LF0RA_1LA1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_0RA---_1RF0LA_1RA1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_3375_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_0LA---_1LF0RA_1LA1LD_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_0RA---_1RF0LA_1RA1RD_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3375_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_0LA1LD_1LF0RA_1LA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_0RA1RD_1RF0LA_1RA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3375_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_0LA1LD_1LF0RA_1LA0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_0RA1RD_1RF0LA_1RA0RD_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3375_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_1LA0LF_1LD0RA_1LC1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_1RA0RF_1RD0LA_1RC1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_3375_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_1LA1LF_1LD0RA_0LA1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_1RA1RF_1RD0LA_0RA1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3375_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_1LA1LF_1LD0RA_0LA1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_1RA1RF_1RD0LA_0RA1RC_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3375_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_1LA1LF_1LD0RA_0LA1RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_1RA1RF_1RD0LA_0RA1LG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3375_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_0LE0RG_1LA1RE_1RD0LE_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3375_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_0LE0RG_1LA1RE_1RD0LG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3375_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_0LE0RG_1LA1RE_1RD0RC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3375_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LC_1LF0RA_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RC_1RF0LA_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3375_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LC_1LF0RG_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RC_1RF0LG_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

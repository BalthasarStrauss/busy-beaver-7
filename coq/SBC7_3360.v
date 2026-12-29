(* SBC7_3360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3360_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0LG_0RA1LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0RG_0LA1RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3360_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0LG_0RA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0RG_0LA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3360_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0LG_0RG1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0RG_0LG1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3360_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0LG_0RG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0RG_0LG1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3360_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0LG_1RC1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0RG_1LC1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3360_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0LG_1RC1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0RG_1LC1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3360_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0LG_1RG1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0RG_1LG1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3360_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0RG_1LA1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0LG_1RA1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3360_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0RG_1LA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0LG_1RA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3360_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0RA1LE_0LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0LA1RE_0RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_3360_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD---_0RA1RG_0LF0RA_1LA1LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD---_0LA1LG_0RF0LA_1RA1RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_3360_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD---_0RA1RG_0LF0RA_1LA1LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD---_0LA1LG_0RF0LA_1RA1RF_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3360_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0LA_1RE---_0LG1RF_1LC0RB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3360_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0RD_0LA1RF_1LD0LC_1RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3360_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0RD_0LA1RF_1LD0LE_1RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

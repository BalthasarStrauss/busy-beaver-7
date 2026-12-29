(* SBC7_1276.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1276) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=8 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1276_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_1LE---_0LA1RF_0RG0RB_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 8%nat A B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1276_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RF_0RE0LC_0LA1LE_1RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1276_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LA0RE_1RF0RC_0RG---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RB1LF_1RC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LB1RF_1LC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RB1LF_1RC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LB1RF_1LC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RB1LF_1RC0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LB1RF_1LC0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RB1LF_1RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LB1RF_1LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RG1LF_1RC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LG1RF_1LC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_10 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RE_1RB1LF_1RC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LE_1LB1RF_1LC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RE_1RB1LF_1RC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LE_1LB1RF_1LC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RE_1RB1LF_1RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LE_1LB1RF_1LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RE_1RB1LF_1RC1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LE_1LB1RF_1LC1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1276_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RE_1RB1LF_1RC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LE_1LB1RF_1LC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

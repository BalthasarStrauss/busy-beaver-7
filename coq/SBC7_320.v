(* SBC7_320.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 320) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB0LG_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB0RG_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1LG_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1RG_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1LG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1RG_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1LG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1RG_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LF_0LE0RE_1RG1LF_0LB1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RF_0RE0LE_1LG1RF_0RB1RA_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_320_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RA_1RB1LF_0LB0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LA_1LB1RF_0RB0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RA_1RB1LF_0LB1LA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LA_1LB1RF_0RB1RA_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RA_1RB1LF_0LB1LD_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LA_1LB1RF_0RB1RD_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RA_1RB1LF_0LB1LD_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LA_1LB1RF_0RB1RD_0LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_320_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RA_1RB1LF_0LB1LD_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LA_1LB1RF_0RB1RD_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RA_1RB1LF_0LB1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LA_1LB1RF_0RB1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_320_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RA_1RB1LF_0LB1LD_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LA_1LB1RF_0RB1RD_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

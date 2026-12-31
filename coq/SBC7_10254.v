(* SBC7_10254.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10254) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10254_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RF_0RE---_1RG1LF_0LA0RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LF_0LE---_1LG1RF_0RA0LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10254_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RF_0RE---_1RG1LF_0LA0RD_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LF_0LE---_1LG1RF_0RA0LD_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10254_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RF_1RE---_0LA1LF_0LA0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LF_1LE---_0RA1RF_0RA0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10254_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RG_0RE---_0RG1LF_0LA0LD_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LG_0LE---_0LG1RF_0RA0RD_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10254_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE---_0RF1RF_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE---_0LF1LF_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10254_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE---_1RA1RF_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE---_1LA1LF_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10254_06 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10254_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE---_1RB1RF_0LA0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE---_1LB1LF_0RA0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10254_08 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_0LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_0RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10254_09 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_0LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_0RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10254_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE0RA_1RB1LC_0LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE0LA_1LB1RC_0RD1LF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10254_11 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE0RB_1LA1LC_0LD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE0LB_1RA1RC_0RD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10254_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE1RF_1RB1LC_---0RA_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE1LF_1LB1RC_---0LA_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10254_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0LE1RF_1RB1LC_0LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0RE1LF_1LB1RC_0RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10254_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1LA_0RE---_---1LF_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1RA_0LE---_---1RF_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

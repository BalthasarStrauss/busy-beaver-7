(* SBC7_10246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10246_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1LD_0RE1LG_1LF1RD_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1RD_0LE1RG_1RF1LD_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=10 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10246_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1LD_0RE1RF_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1RD_0LE1LF_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LD1LF_0LA0RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RD1RF_0RA0LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LD1LF_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RD1RF_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF---_0LA0RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF---_0RA0LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10246_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0LB_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0RB_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_06 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0LD_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0RD_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RA_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LA_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_08 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RA_0LA1LD_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LA_0RA1RD_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_09 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RA_0LA1LD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LA_0RA1RD_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RA_0LA1LD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LA_0RA1RD_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10246_11 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RA_0LA1LD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LA_0RA1RD_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RA_0LA1LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LA_0RA1RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RA_0LA1LD_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LA_0RA1RD_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10246_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RA_0LA1LD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LA_0RA1RD_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

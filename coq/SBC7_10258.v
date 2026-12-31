(* SBC7_10258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RC1LF_0LA0LD_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LC1RF_0RA0RD_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RC1LF_0LA0LD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LC1RF_0RA0RD_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10258_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RC1LF_0LA0LD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LC1RF_0RA0RD_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RC1LF_0LA0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LC1RF_0RA0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RC1LF_0LA0LD_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LC1RF_0RA0RD_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RC1LF_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LC1RF_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10258_06 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RC1LF_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LC1RF_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RC1LF_0LA1RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LC1RF_0RA1LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10258_08 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RG1LF_0LA0LD_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LG1RF_0RA0RD_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10258_09 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_1LE0RA_1RF1RF_1RA0LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_10258_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RF_1LE---_0LA1LE_0RE1RB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LF_1RE---_0RA1RE_0LE1LB_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10258_11 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0LB_0RE---_1LF1RA_1LG0LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF0LB_0LA---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF0RB_0RA---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF0LB_0LA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF0RB_0RA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10258_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF0LB_0LA---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF0RB_0RA---_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

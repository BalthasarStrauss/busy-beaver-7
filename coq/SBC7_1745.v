(* SBC7_1745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1745_00 : ~halts (TM_from_str "1RB0LC_0LA0LG_1LD1LD_1LE0LB_1RF0LC_1LA0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_1RD1RD_1RE0RB_1LF0RC_1RA0LF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1745_01 : ~halts (TM_from_str "1RB0LC_0LA0LG_1LD1LE_0RE0RE_1LB1RF_1RD1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_1RD1RE_0LE0LE_1RB1LF_1LD1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1745_02 : ~halts (TM_from_str "1RB0LC_0LA0LG_1LD1LE_0RE0RF_1LB1RF_1RD1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_1RD1RE_0LE0LF_1RB1LF_1LD1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1745_03 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_0RF0RD_1LB1RC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1745_04 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_0RF0RD_1LB1RC_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1745_05 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_0RF0RD_1LB1RC_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1745_06 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_0RF0RD_1LB1RC_0RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1745_07 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_0RF0RD_1RA1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1745_08 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_1RF0RD_1LB1RC_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1745_09 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_1RF0RD_1LB1RC_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1745_10 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_1RF0RD_1LB1RC_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1745_11 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_1RF0RD_1LF1RC_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1745_12 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_1RF0RD_1RA1RC_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1745_13 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_1RF0RD_1RA1RC_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1745_14 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE---_1RF0RD_1RG1RC_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7_1444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1444_00 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RD_0LE0RD_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LD_0RE0LD_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1444_01 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RD_0LE1LB_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LD_0RE1RB_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1444_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RD_0LE1LB_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LD_0RE1RB_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1444_03 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RD_0LE1LG_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LD_0RE1RG_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1444_04 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RD_0LE1RB_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LD_0RE1LB_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1444_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RD_0LE1RG_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LD_0RE1LG_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1444_06 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RD_0LE1RG_1RC1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LD_0RE1LG_1LC1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1444_07 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RD_0LE1RG_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LD_0RE1LG_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1444_08 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RG_1RD0RE_1LF1RB_0LB1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1444_09 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1LE_0LE0RE_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1RE_0RE0LE_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1444_10 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0LA0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1444_11 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0RD1LE_0RB0RG_0LA0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1444_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0RD1LE_0RB0RG_0LA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1444_13 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0RE0LD_0RG1LF_0LA0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1444_14 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0RE0RG_---1LF_0LA0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

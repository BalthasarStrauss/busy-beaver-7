(* SBC7_2856.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2856) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2856_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD1LC_1RB0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD1RC_1LB0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_2856_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD1LC_1RB1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD1RC_1LB1LG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2856_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD1LG_1RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD1RG_1LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2856_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD1LG_1RB1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD1RG_1LB1LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2856_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD1LG_1RB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD1RG_1LB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2856_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC0LE_1LD1LG_1RB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RC0RE_1RD1RG_1LB1LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2856_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE0LE_1LA0LC_1RG1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2856_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE0LE_1LA0LC_1RG1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2856_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE0LE_1LA0LE_1RG1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2856_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE0LE_1LA0LE_1RG1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2856_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LA0LC_1RG1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2856_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LA0LE_1RG1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2856_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LA0LE_1RG1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_2856_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LB0LC_1RG1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2856_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LC0LE_1LD1LG_1RB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RC0RE_1RD1RG_1LB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

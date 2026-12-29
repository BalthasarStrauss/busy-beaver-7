(* SBC7_469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_469_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1RC1LE_1LF0LD_1LA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1LC1RE_1RF0RD_1RA0LG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_469_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1RC1LE_1LF0LD_1LA0RG_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1LC1RE_1RF0RD_1RA0LG_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_469_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1RC1LE_1LF0LD_1LA0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1LC1RE_1RF0RD_1RA0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_469_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1RC1LE_1LF0LD_1LA0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1LC1RE_1RF0RD_1RA0LG_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_469_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RD_0LE0LE_1RF1LC_1RB0RF_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_469_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RD_0LE0LE_1RF1LC_1RB0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_469_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE0RB_1RA0LF_1LD0LB_1RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_469_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE0RB_1RA0LF_1LD0LB_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_469_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE0RD_1RA0LF_1LD0LB_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_469_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE0RG_0LF0LF_1RA0LB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_469_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE0RG_1RD0LF_1RA0LB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_469_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE1LB_0LF1LC_1RA1LB_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_469_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE1LG_0LF1LB_1RE1RA_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_469_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE1RE_0LF0LD_1RG1LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_469_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE1RE_0LF0LD_1RG1LD_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

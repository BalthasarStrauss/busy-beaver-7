(* SBC7_9584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9584_00 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_0LC0RG_1LF1RC_0LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9584_01 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_0LC0RG_1LF1RC_0LA0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9584_02 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1LE_0LA0RB_1LD1RF_1RG0RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9584_03 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RC_1LA---_1LG1LF_0RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LC_1RA---_1RG1RF_0LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9584_04 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RC_1LA---_1LG1LF_1RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LC_1RA---_1RG1RF_1LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9584_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1RD_1LA0RA_0LG0LF_0RE---_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9584_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1RD_1LA0RA_0LG1LF_0RD---_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9584_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RD_1LD1RA_1LF1RF_0LG0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_9584_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RD_1LD1RA_1LF1RF_0LG0LA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_9584_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RD_1LD1RA_1LF1RF_0LG0LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_9584_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RD_1LE1RA_1LF1RF_0LG0LA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_9584_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RD_1LE1RA_1LF1RF_0LG0LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9584_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RD_1LE1RA_1LF1RF_0LG0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9584_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RD_1LE1RA_1LF1RF_1LG0LA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9584_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RG_1LC1LE_1LF1RF_0LA0LA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7_10746.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10746) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10746_00 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10746_01 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_1RF0LE_1LD1LE_---1RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10746_02 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RB_1LE0LC_1LF1LE_1RA---_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10746_03 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RB_1LE0LC_1LF1LE_1RA---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10746_04 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RB_1RE0LC_1LF1LE_1RA---_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10746_05 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RB_1RE0LC_1LF1LE_1RA---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10746_06 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RE_1RG0LE_0RG0LF_0RB---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10746_07 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RE_1RG0LE_0RG0RF_0LB---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10746_08 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RE_1RG0LE_0RG0RF_1LG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10746_09 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RE_1RG0LE_0RG1RF_1LD---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10746_10 : ~halts (TM_from_str "1RB1RB_1RC1RG_1RD1LA_1LE---_1RA0LF_1LB1LE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10746_11 : ~halts (TM_from_str "1RB1RB_1RC1RG_1RD1RG_1LE---_1RA0LF_1LB1LE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10746_12 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0LB_1RG1LE_1LF0RF_0LD1RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD0RB_1LG1RE_1RF0LF_0RD1LG_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10746_13 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0LG_1RF1LE_1LC0RC_0RE1LA_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD0RG_1LF1RE_1RC0LC_0LE1RA_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10746_14 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0RC_1RF1LE_0LF0LF_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD0LC_1LF1RE_0RF0RF_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

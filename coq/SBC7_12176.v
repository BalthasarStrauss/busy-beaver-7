(* SBC7_12176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=010110 d1a=01011 *)
Lemma sbc7_12176_00 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_---0LE_0LC1LF_1RB0LG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LA_---0RE_0RC1RF_1LB0RG_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=010110 d1a=01011 *)
Lemma sbc7_12176_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_---0LE_0LC1LF_1RB0LG_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LA_---0RE_0RC1RF_1LB0RG_1LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_12176_02 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_---0LE_0LC1LG_1RB0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LA_---0RE_0RC1RG_1LB0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_12176_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_---0LE_0LC1LG_1RB0LG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LA_---0RE_0RC1RG_1LB0RG_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12176_04 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_1LB1RE_0RE0LD_---0RG_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12176_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_1LB1RE_0RG0RF_---0LD_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=010110 d1a=01011 *)
Lemma sbc7_12176_06 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_1LG0LE_0LC1LF_1RB0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LA_1RG0RE_0RC1RF_1LB0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=010110 d1a=01011 *)
Lemma sbc7_12176_07 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_1LG0LE_0LC1LF_1RB0LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LA_1RG0RE_0RC1RF_1LB0RB_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12176_08 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA0RC_---0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12176_09 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA0RC_---1RG_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12176_10 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA0RC_---1RG_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12176_11 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA0RE_---0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12176_12 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA0RE_---1RG_1LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12176_13 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA0RE_---1RG_1LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12176_14 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA0RE_---1RG_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7_9504.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9504) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9504_00 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LF1LD_1RA---_0LG0RB_1RG1LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RF1RD_1LA---_0RG0LB_1LG1RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9504_01 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0RB0LA_0RE0LF_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0LB0RA_0LE0RF_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9504_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0RB0LA_0RF---_---0LC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0LB0RA_0LF---_---0RC_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9504_03 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0RB0LA_0RF---_0LC0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0LB0RA_0LF---_0RC0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9504_04 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0RB0LA_0RF---_0LC0LE_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0LB0RA_0LF---_0RC0RE_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9504_05 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0RB0LA_0RF---_0LC0LE_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0LB0RA_0LF---_0RC0RE_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9504_06 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0RB0LA_0RF---_0LG0LF_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0LB0RA_0LF---_0RG0RF_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9504_07 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0RB0LA_0RF---_0RB0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0LB0RA_0LF---_0LB0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_9504_08 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RE0RD_1RB0LE_1LF0RG_0LG---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LE0LD_1LB0RE_1RF0LG_0RG---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9504_09 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RF1RD_---0LA_1RA0LF_1LA1RG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9504_10 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RG0LD_1LE---_0LF0RA_0LB0RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LG0RD_1RE---_0RF0LA_0RB0LD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9504_11 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RG0LD_1LE---_0LF0RA_0LB0RD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LG0RD_1RE---_0RF0LA_0RB0LD_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9504_12 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RG0LD_1LE---_0LF0RA_0LB1RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LG0RD_1RE---_0RF0LA_0RB1LD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9504_13 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RG0LD_1LE---_0LF0RA_0LB1RD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LG0RD_1RE---_0RF0LA_0RB1LD_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9504_14 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RG0LD_1LE---_1RA0LF_0LB1RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LG0RD_1RE---_1LA0RF_0RB1LD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

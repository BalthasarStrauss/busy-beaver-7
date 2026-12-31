(* SBC7_9987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9987_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_0RD1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_0LD1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9987_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_1RD0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_1LD0RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9987_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_1RD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_1LD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9987_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_1RD1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_1LD1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9987_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA0RG_---1RB_1RG1LD_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LE0RD_1RA0LG_---1LB_1LG1RD_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9987_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_9987_06 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RF0LD_1LE0RA_0RA---_0LG1RC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LF0RD_1RE0LA_0LA---_0RG1LC_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9987_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG0LD_0LE---_1LF1LA_0LC0LE_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LG0RD_0RE---_1RF1RA_0RC0RE_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9987_08 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG0LD_0LE---_1LF1LA_0LC0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LG0RD_0RE---_1RF1RA_0RC0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9987_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG0LD_0LE---_1LF1LG_0LC0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LG0RD_0RE---_1RF1RG_0RC0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9987_10 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE0LD_1LA---_1RF1RF_0LC0RG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1RE0RD_1RA---_1LF1LF_0RC0LG_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9987_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1RD_1LA0RC_0LC0LA_1RB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1RE1LD_1RA0LC_0RC0RA_1LB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9987_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1RD_1LA0RC_0LC0LA_1RB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1RE1LD_1RA0LC_0RC0RA_1LB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=100 d1a=1 *)
Lemma sbc7_9987_13 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD1LA_1LE1RC_---0LF_0LA0RG_0LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;0;0] [1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_9987_14 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD1LA_1LF1RE_0RD1LB_0LA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

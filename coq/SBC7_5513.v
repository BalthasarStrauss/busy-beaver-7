(* SBC7_5513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5513_00 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RE1LD_1LB1RE_0RD1LA_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_1LE1RD_1RB1LE_0LD1RA_0LA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5513_01 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RE1LD_1LB1RE_0RD1LA_0RF0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_1LE1RD_1RB1LE_0LD1RA_0LF0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5513_02 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RE1LD_1LB1RE_0RD1LA_1RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_1LE1RD_1RB1LE_0LD1RA_1LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_5513_03 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LD1LC_1RE0LB_1LC0RF_0RD1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1RD1RC_1LE0RB_1RC0LF_0LD1LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5513_04 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_5513_05 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RD1LB_0RE1RG_1RF1RC_1LD---_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5513_06 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RD1LB_0RE1RG_1RF1RC_1RB---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5513_07 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RD1LB_0RE1RG_1RF1RC_1RB---_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5513_08 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RD1LB_0RE1RG_1RF1RC_1RB---_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5513_09 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5513_10 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RF1LD_1LE1RF_0LC0RB_0RD1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1LF1RD_1RE1LF_0RC0LB_0LD1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5513_11 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RF1LD_1LE1RF_0LC0RF_0RD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1LF1RD_1RE1LF_0RC0LF_0LD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5513_12 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RF1LD_1LE1RF_0LC1RB_0RD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1LF1RD_1RE1LF_0RC1LB_0LD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5513_13 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE1RD_1LB1RE_1RA0LF_0LG1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5513_14 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE1RD_1LB1RE_1RA0LF_1LG1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

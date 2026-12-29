(* SBC7_3623.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3623) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3623_00 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RB1RD_0LF0RE_1LD0RC_0RA1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3623_01 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LC_0RB1RE_1LF0RD_0LA0LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3623_02 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LC_0RB1RE_1LF0RD_0RD0LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3623_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LC_0RB1RE_1LF0RD_1LB0LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3623_04 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LC_0RB1RE_1LF0RD_1RE0LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3623_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RE0LD_0RE1LC_1RA0LF_0LD1RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3623_06 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RF0LD_0LE0RB_0LC1LF_1RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LF0RD_0RE0LB_0RC1RF_1LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3623_07 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RF0LD_0LE1RG_0LC1LF_1RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LF0RD_0RE1LG_0RC1RF_1LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3623_08 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RF1LD_1RA1LC_---0LD_1RA0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3623_09 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RF1RD_---1LA_1LF1LC_0RE1RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_3623_10 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0LA_1RF1LC_0RG0RB_0RG0RE_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3623_11 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RB_0LA0RE_0RF0LG_1LC1RA_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3623_12 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RB_0LA0RE_0RF0LG_1LC1RA_0LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3623_13 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RB_0LA0RE_0RF0LG_1LC1RA_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3623_14 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RB_0LA0RE_0RF0LG_1LC1RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

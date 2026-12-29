(* SBC7_4143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4143_00 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RD_1RF0LE_1LB0LE_1RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4143_01 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RF_1LG1LB_0LB1RF_0RC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4143_02 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RF_1RF1LB_0LB0LG_0RC0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4143_03 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RF_1RF1LB_0LB0LG_0RC0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4143_04 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RF_1RF1LB_0LB1LG_0RC0RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_4143_05 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1LA_0RF0LE_1RG0LC_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_4143_06 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1RA_1RC1RE_1LG1LF_---0RB_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1LA_1LC1LE_1RG1RF_---0LB_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_4143_07 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1RD_0LG1LE_1LA0RB_0RC---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1RD1LD_0RG1RE_1RA0LB_0LC---_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4143_08 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RB_1LB0RB_---1LA_0LD0LG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LB_1RB0LB_---1RA_0RD0RG_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4143_09 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4143_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4143_11 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4143_12 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4143_13 : ~halts (TM_from_str "1RB0LF_1RC0LF_0LD0LG_1RF0RE_0RD---_1LB0RG_0LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4143_14 : ~halts (TM_from_str "1RB0LF_1RC0LF_0LD0LG_1RF0RE_0RD---_1LB1RG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

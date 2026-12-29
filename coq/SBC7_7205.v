(* SBC7_7205.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7205) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7205_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RD_0LE---_1RA0LF_1RE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7205_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RD_0LE---_1RA0LF_1RF1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7205_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RE_0LC---_0LF1LF_1RA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7205_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RE_1LC---_0LF1LF_1RA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7205_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RF_0LE---_1RA0LF_0LE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7205_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RF_1LE---_1RA0LF_0LE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7205_06 : ~halts (TM_from_str "1RB1LB_0LB0RC_0RD0LG_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7205_07 : ~halts (TM_from_str "1RB1LB_0LB0RC_0RD1LA_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7205_08 : ~halts (TM_from_str "1RB1LB_0LB1LC_1LD0RF_0LE0LB_1LA1LF_---1RG_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RB1RC_1RD0LF_0RE0RB_1RA1RF_---1LG_1LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7205_09 : ~halts (TM_from_str "1RB1LB_0LB1LC_1LD0RF_0LE0RA_1LA1LF_---1RG_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RB1RC_1RD0LF_0RE0LA_1RA1RF_---1LG_1LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_7205_10 : ~halts (TM_from_str "1RB1LB_0LC---_0LD0RD_1RE1LG_0RF0LA_1RC0RE_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_0RD0LD_1LE1RG_0LF0RA_1LC0LE_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_7205_11 : ~halts (TM_from_str "1RB1LB_0LC---_0LD0RD_1RE1LG_0RF0LA_1RC1RD_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_0RD0LD_1LE1RG_0LF0RA_1LC1LD_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7205_12 : ~halts (TM_from_str "1RB1LB_0LC---_0RA0RD_1RE0LG_1LF0RG_1LD0LF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_0LA0LD_1LE0RG_1RF0LG_1RD0RF_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7205_13 : ~halts (TM_from_str "1RB1LB_0LC---_1LD0LC_0LE0LA_1RF1LE_1RG0LG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RD0RC_0RE0RA_1LF1RE_1LG0RG_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7205_14 : ~halts (TM_from_str "1RB1LB_0LC---_1LD0RD_0LE1RG_1RF1LC_0RC0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RD0LD_0RE1LG_1LF1RC_0LC0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

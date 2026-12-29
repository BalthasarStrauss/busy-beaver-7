(* SBC7_1333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1333_00 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RB_0LE---_1LF1LF_0LG0RB_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD1LB_0RE---_1RF1RF_0RG0LB_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1333_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RB_0LE---_1LF1LF_0LG0RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD1LB_0RE---_1RF1RF_0RG0LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1333_02 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RB_0LE---_1RD1LF_0LG0RB_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD1LB_0RE---_1LD1RF_0RG0LB_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1333_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RB_0LE---_1RD1LF_0LG0RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD1LB_0RE---_1LD1RF_0RG0LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1333_04 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RF_0LE---_1LA0RD_0RG0RE_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1333_05 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RF_0LE---_1LA0RD_1RG0RE_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1333_06 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RF_0LE0LG_1LA0RD_1LF0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1333_07 : ~halts (TM_from_str "1RB0LB_0RC0RB_1RD0RA_0LE1LD_1LG0LF_1LD---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1333_08 : ~halts (TM_from_str "1RB0LB_0RC0RC_0RD0RG_1RE0LE_0LF0RA_1LD1RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1333_09 : ~halts (TM_from_str "1RB0LB_0RC0RC_0RD1RF_1RE0LF_1LD1RA_1LE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LC_0LD1LF_1LE0RF_1RD1LA_1RE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1333_10 : ~halts (TM_from_str "1RB0LB_0RC0RC_1LD0RE_1LE1RB_0LA1RF_0RD0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1333_11 : ~halts (TM_from_str "1RB0LB_0RC0RC_1LD1RE_1LE1RB_0LA1RF_0RD0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111110 d1a=11111 *)
Lemma sbc7_1333_12 : ~halts (TM_from_str "1RB0LB_0RC0RC_1RD0RG_1LE1LB_0LF1LD_0LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LC_1LD0LG_1RE1RB_0RF1RD_0RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=01 *)
Lemma sbc7_1333_13 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LB0LD_1LE1RE_1RF0LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=01 *)
Lemma sbc7_1333_14 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LB0LD_1LE1RE_1RF0LC_0RC0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

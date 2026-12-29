(* SBC7_3944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3944_00 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RE---_1LF0RF_0LC1RD_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LE---_1RF0LF_0RC1LD_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3944_01 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RE---_1LF0RF_0LC1RD_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LE---_1RF0LF_0RC1LD_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3944_02 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RE---_1LF0RF_0LC1RD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LE---_1RF0LF_0RC1LD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3944_03 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RE1LG_1LF1RD_0LC---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LE1RG_1RF1LD_0RC---_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3944_04 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LA0LD_0RE---_1LF0RF_0LG0RF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RA0RD_0LE---_1RF0LF_0RG0LF_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3944_05 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LA0LD_0RE---_1LF0RF_0LG1RD_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RA0RD_0LE---_1RF0LF_0RG1LD_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3944_06 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RD1RD_1LE1RA_1LG0LF_1LD1LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3944_07 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RE1LD_1RB---_1LC1RF_0LG0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3944_08 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RE1LD_1RB---_1RF0LC_0LG0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3944_09 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RE1LD_1RB---_1RF0LF_0LG0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3944_10 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RE1LD_1RB---_1RF1RF_0LG0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3944_11 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RE1LD_1RB---_1RF1RG_0LG0RA_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3944_12 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RE1LD_1RB---_1RF1RG_0LG0RD_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3944_13 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RE1LD_1RB---_1RF1RG_0LG0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3944_14 : ~halts (TM_from_str "1RB0LF_1LB0RC_1LF0RD_1LE0LA_1RB---_0LG1RD_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_1RF0LD_1RE0RA_1LB---_0RG1LD_0LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

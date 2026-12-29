(* SBC7_3061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_3061_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LF_0LE1LE_1LA1LC_0LG0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1RF_0RE1RE_1RA1RC_0RG0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_3061_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LF_0LE1LE_1LA1LC_1LB0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1RF_0RE1RE_1RA1RC_1RB0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3061_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LF_1LG1LE_1LA1LE_---0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1RF_1RG1RE_1RA1RE_---0RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3061_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LF_1LG1LE_1LA1LE_---0LG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1RF_1RG1RE_1RA1RE_---0RG_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3061_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LF_1LG1LE_1LA1LE_---0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1RF_1RG1RE_1RA1RE_---0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3061_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LF_1LG1LE_1LA1RC_---0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1RF_1RG1RE_1RA1LC_---0RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3061_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RC_1RE1LA_1LF0RG_0LC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1LC_1LE1RA_1RF0LG_0RC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3061_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RE_0LA1LD_1RG0RF_---0RC_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3061_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RE_0LA1LD_1RG0RF_---0RC_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3061_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RE_0LA1LD_1RG0RF_---0RC_1LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_3061_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RB_1LE0LB_0LB0LA_0RG---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3061_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RC_0LE0LF_1LA0RD_0RB0LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3061_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RC_0LE0LF_1LA0RD_0RB0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3061_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RC_0LE0LF_1LA0RD_0RB0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3061_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RC_0LE0LF_1LA0RD_0RB1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

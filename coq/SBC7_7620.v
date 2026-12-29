(* SBC7_7620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7620_00 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RF_1LE0LG_0LA0LA_1LD1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LF_1RE0RG_0RA0RA_1RD1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7620_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LE_0LA0LD_0RF---_0LG1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RE_0RA0RD_0LF---_0RG1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7620_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LE_0LA0LD_0RF---_0LG1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RE_0RA0RD_0LF---_0RG1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_7620_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LE_0LA0LD_0RF---_0LG1RB_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RE_0RA0RD_0LF---_0RG1LB_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7620_04 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LE_0LA0LD_0RF---_0LG1RB_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RE_0RA0RD_0LF---_0RG1LB_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_7620_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LE_0LA0LF_0RF---_0LG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RE_0RA0RF_0LF---_0RG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_7620_06 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LE_0LA0LF_0RF---_0LG1RB_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RE_0RA0RF_0LF---_0RG1LB_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7620_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LF_1LE0LD_0LA0LA_1RG---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RF_1RE0RD_0RA0RA_1LG---_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7620_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LG_0LE0LC_1LA0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RG_0RE0RC_1RA0LF_1LE1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7620_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0LF0RE_1LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0RF0LE_1RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7620_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0LF0RE_1LB0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0RF0LE_1RB0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_7620_11 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0LF1LB_1LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0RF1RB_1RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7620_12 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0RA0LB_1RB0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0LA0RB_1LB0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_7620_13 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0RA0LB_1RB0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0LA0RB_1LB0RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_7620_14 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0RA1LB_---1RB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0LA1RB_---1LB_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

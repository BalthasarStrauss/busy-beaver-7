(* SBC7_5735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5735_00 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_1RD0LA_1RF1LC_0RA1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_1LD0RA_1LF1RC_0LA1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5735_01 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_1RD0LA_1RF1LG_0RA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_1LD0RA_1LF1RG_0LA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5735_02 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LC1LD_1LA0LA_0LB1LF_0RG---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1RC1RD_1RA0RA_0RB1RF_0LG---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5735_03 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LF1LD_0RA---_1LB1RD_0LG0LF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1RF1RD_0LA---_1RB1LD_0RG0RF_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_5735_04 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RE1LD_0LB0LG_0RF0LE_1RG---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;0] [1;1;1;0;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_5735_05 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RE1LD_0LB0LG_0RF1RD_1RG---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;0] [1;1;1;0;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5735_06 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RD1RA_1RF0RD_0RG0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5735_07 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RD1RA_1RF0RD_1RG0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5735_08 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LG1LD_1RA0RF_1RD---_0RA1LC_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5735_09 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LG1LD_1RA0RF_1RD---_0RA1LC_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5735_10 : ~halts (TM_from_str "1RB0RE_0LC0LF_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RF_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5735_11 : ~halts (TM_from_str "1RB0RE_0LC0LF_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RF_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5735_12 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1RD_0LA1RD_1RC1LF_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1LD_0RA1LD_1LC1RF_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5735_13 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1RD_0LA1RD_1RC1LF_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1LD_0RA1LD_1LC1RF_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5735_14 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

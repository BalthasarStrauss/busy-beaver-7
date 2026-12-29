(* SBC7_228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_228_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LF1LA_1RF0LE_1LB0RD_1RE0RG_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_228_01 : ~halts (TM_from_str "1RB---_0LC0LE_0LA0RD_1RE1LF_1RF0RC_0LG0RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RA0LD_1LE1RF_1LF0LC_0RG0LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_228_02 : ~halts (TM_from_str "1RB---_0LC0LE_0LD0RD_1RE1LF_0RF0RG_1LC0LA_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RD0LD_1LE1RF_0LF0LG_1RC0RA_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_228_03 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LB_0RE0LA_1RF0LD_0RG1RB_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RD1RB_0LE0RA_1LF0RD_0LG1LB_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_228_04 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LB_0RE0LA_1RF0RB_0RG1RB_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RD1RB_0LE0RA_1LF0LB_0LG1LB_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_228_05 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LB_0RE0LA_1RF0RC_0RG1LE_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RD1RB_0LE0RA_1LF0LC_0LG1RE_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_228_06 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LB_0RE0LA_1RF1LC_0RG1RB_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LG1LB_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_228_07 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LB_1RE0LA_1RF1LF_0RG1RB_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RD1RB_1LE0RA_1LF1RF_0LG1LB_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_228_08 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010010 d1a=01 *)
Lemma sbc7_228_09 : ~halts (TM_from_str "1RB---_0LC0LE_0LF0RD_1RE0RF_1RC1LG_1RA1RG_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RF0LD_1LE0LF_1LC1RG_1LA1LG_1RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_228_10 : ~halts (TM_from_str "1RB---_0LC0LE_0LG0RD_1RE1LF_0RF0RB_1LG0LA_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RG0LD_1LE1RF_0LF0LB_1RG0RA_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_228_11 : ~halts (TM_from_str "1RB---_0LC0LE_0RA1LD_0LE1RB_1RF1LE_1RG0RD_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_228_12 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LB_1RC1RF_1RC0LA_1LC0RG_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD1RB_1LC1LF_1LC0RA_1RC0LG_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_228_13 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LB_1RC1RG_1RF0LA_1LD0RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD1RB_1LC1LG_1LF0RA_1RD0LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_228_14 : ~halts (TM_from_str "1RB---_0LC0LE_1LE1RD_0RC0LE_0LF0RF_1RB1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RE1LD_0LC0RE_0RF0LF_1LB1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

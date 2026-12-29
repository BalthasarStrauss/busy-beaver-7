(* SBC7_010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_010_00 : ~halts (TM_from_str "1RB---_1LB0RC_0RE1LD_1RB0LF_1RF1RF_0LG0RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_010_01 : ~halts (TM_from_str "1RB---_1LB0RC_1LD1RC_0LE1RB_1LG1LF_0LG1LD_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RD1LC_0RE1LB_1RG1RF_0RG1RD_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_010_02 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RE_1RE0LE_0RF1LC_1LD1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_010_03 : ~halts (TM_from_str "1RB---_1LB1RC_1LF1RD_0RE0RF_0LC0RA_1RE0LG_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_010_04 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_1LE0RF_1RG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_010_05 : ~halts (TM_from_str "1RB---_1LC---_0LF0RD_0RE0LE_1LC1RG_1RD1RB_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_010_06 : ~halts (TM_from_str "1RB---_1LC---_1RE0LD_1LC0LE_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_010_07 : ~halts (TM_from_str "1RB---_1LC0LA_0LE1LD_1LB0RG_1LF1LF_1RD0LD_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RE1RD_1RB0LG_1RF1RF_1LD0RD_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_010_08 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF1LF_1RD0LD_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF1RF_1LD0RD_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_010_09 : ~halts (TM_from_str "1RB---_1LC0LA_1LF1RD_1RG0LE_1LB0LE_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RF1LD_1LG0RE_1RB0RE_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_010_10 : ~halts (TM_from_str "1RB---_1LC0LA_1RD1RD_1LF0RE_0RC0RE_1LG1LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LD1LD_1RF0LE_0LC0LE_1RG1RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_010_11 : ~halts (TM_from_str "1RB---_1LC0LA_1RG1RD_0LG1LE_1RC0LF_1LD1LF_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LG1LD_0RG1RE_1LC0RF_1RD1RF_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_010_12 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RE0LC_1LF0RG_0RE0LB_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_010_13 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1LG0RE_1RF0LG_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_010_14 : ~halts (TM_from_str "1RB---_1LC0LD_0RB0LD_0LE1LB_1LF0RF_0RG1LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LB0RD_0RE1RB_1RF0LF_0LG1RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

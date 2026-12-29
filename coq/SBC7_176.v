(* SBC7_176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_176_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0RC_1LE0RF_0LF0LE_0LG1RA_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LD0LC_1RE0LF_0RF0RE_0RG1LA_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_176_01 : ~halts (TM_from_str "1RB---_0LC0LE_1LA0RD_1RE0RD_0LF0RG_1LB1LF_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RA0LD_1LE0LD_0RF0LG_1RB1RF_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_176_02 : ~halts (TM_from_str "1RB---_0LC0LE_1LA0RD_1RE1RB_0LF0RG_1LB1LF_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RA0LD_1LE1LB_0RF0LG_1RB1RF_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_176_03 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LB_1LA1RG_1LF0RE_0RD1RB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD1RB_1RA1LG_1RF0LE_0LD1LB_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_176_04 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LB_1RC1RF_1RC0LA_1LC0RG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD1RB_1LC1LF_1LC0RA_1RC0LG_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_176_05 : ~halts (TM_from_str "1RB---_0LC0LE_1LE1RD_0RC0LE_0LF0RA_1RB1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_176_06 : ~halts (TM_from_str "1RB---_0LC0LE_1LF0RD_1LA1RF_1LD1LC_1RG0LB_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RF0LD_1RA1LF_1RD1RC_1LG0RB_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_176_07 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1LD_1LE1RG_0LB0RC_0RD1LA_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RF1RD_1RE1LG_0RB0LC_0LD1RA_0LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_176_08 : ~halts (TM_from_str "1RB---_0LC0LE_1RD0RB_1RE0RD_1LF0RC_1LA0LG_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_176_09 : ~halts (TM_from_str "1RB---_0LC0LE_1RF0LD_1LE1LF_1LB0RG_0RE0LB_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF0RD_1RE1RF_1RB0LG_0LE0RB_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_176_10 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG0LE_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG0RE_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_176_11 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG0LE_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG0RE_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_176_12 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG0LE_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG0RE_0LD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_176_13 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG0LE_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG0RE_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_176_14 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG1RE_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG1LE_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7_061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 61) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_061_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE0RE_1RB1LF_0LB1LA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE0LE_1LB1RF_0RB1RA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_061_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_0RA1LF_0LB1LA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_0LA1RF_0RB1RA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_061_02 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_061_03 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LB_1LE1LA_0LF0RA_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RB_1RE1RA_0RF0LA_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_061_04 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LE_1LE1LG_0LF0RA_0LG1LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RE_1RE1RG_0RF0LA_0RG1RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_061_05 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RD_1LE1LA_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD0LD_1RE1RA_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_061_06 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RG_1RE0RB_1LF0RC_1LG1LC_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_061_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1LA_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1RA_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_061_08 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1LB_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1RB_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_061_09 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LE0RF_0LF1LC_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RE0LF_0RF1RC_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_061_10 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LE0RF_0LF1RB_0LG1LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RE0LF_0RF1LB_0RG1RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_061_11 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LE1RB_0LF1LC_0LG1LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RE1LB_0RF1RC_0RG1RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_061_12 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RF_1LE1LA_0LF0RA_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LF_1RE1RA_0RF0LA_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_061_13 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF0LA_0RE0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF0RA_0LE0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_061_14 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF0LA_1LB0LG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF0RA_1RB0RG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

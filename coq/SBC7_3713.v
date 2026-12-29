(* SBC7_3713.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3713) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_3713_00 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD0LF_1LF1RE_0RD1LG_0LB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0RD0RF_1RF1LE_0LD1RG_0RB---_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E B E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3713_01 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD0RD_1RE0RD_1LB1RF_0RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3713_02 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD0RG_1RG1LA_1LF0LC_1LC0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0RD0LG_1LG1RA_1RF0RC_1RC0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3713_03 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3713_04 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD---_1RE0RG_0RF0LG_1LG0LC_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD---_1LE0LG_0LF0RG_1RG0RC_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3713_05 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD---_1RE0RG_0RF0LG_1LG1RE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD---_1LE0LG_0LF0RG_1RG1LE_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_3713_06 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD---_1RE1RF_0LB0LF_0RG0RB_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD---_1LE1LF_0RB0RF_0LG0LB_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3713_07 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0LD_0RE1LF_1LC1RC_0LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0RD_0LE1RF_1RC1LC_0RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3713_08 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1LA0LA_1LB1LF_0LG0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LC_1RA0RA_1RB1RF_0RG0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3713_09 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1LA0LA_1LB1LF_0LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LC_1RA0RA_1RB1RF_0RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3713_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1LA0LA_1LB1LF_1LG0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LC_1RA0RA_1RB1RF_1RG0RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3713_11 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1LA0LA_1LB1LF_1LG0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LC_1RA0RA_1RB1RF_1RG0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3713_12 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1LA0LA_1LB1LF_1LG0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LC_1RA0RA_1RB1RF_1RG0RD_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3713_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1RE1RA_1LB1RF_0RG---_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3713_14 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RC_1RE1RG_1LB1RF_0RA---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

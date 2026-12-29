(* SBC7_063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 63) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_063_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE0RG_1RF1LC_0RC0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE0LG_1LF1RC_0LC0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_063_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1LC_1LA1LF_0LG0RA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1RC_1RA1RF_0RG0LA_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_063_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1LG_1RB1LC_0LD0RA_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1RG_1LB1RC_0RD0LA_0LG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_063_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RB1LC_0LE0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LB1RC_0RE0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_063_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LF_0LE1RG_1RB1LC_1RB0RA_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RF_0RE1LG_1LB1RC_1LB0LA_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_063_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RG_0LE0RF_1RC0LB_0RC0LA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_063_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RG_0LE1RE_1RA1LF_0RG0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_063_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_1RE1RA_1LC1LF_0RC1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_063_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1RE0RC_1LF1RE_1LD1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1LE0LC_1RF1LE_1RD1RB_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_063_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RD_1LE0RB_1RF1LA_1LE0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LD_1RE0LB_1LF1RA_1RE0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_063_10 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0RE0RB_1LF1LB_1LG0LE_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_0LE0LB_1RF1RB_1RG0RE_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_063_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_1LE0LG_0RF0LD_1RB1RA_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_063_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1LE1LF_0LG0LB_0LB0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_063_13 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_0LF0RA_1LD1RF_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_063_14 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LA_1RE0LE_0LF0RA_1LD1RF_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

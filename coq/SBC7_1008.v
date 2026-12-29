(* SBC7_1008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1008_00 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RE_0RE0LG_0RF0RC_0LG1LA_1LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1008_01 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RE_0RE0RE_0RF0RC_0LG1LA_1LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1008_02 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RE_0RE0RG_0RF0RC_0LG1LA_1LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1008_03 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RF_0LE1RA_1LG0RF_0RG0RC_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1008_04 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RF_1LD0LE_1RA1LD_1RG0RC_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1008_05 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RG_0RE0RC_1RF0LF_1LE1RA_0LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1008_06 : ~halts (TM_from_str "1RB---_1RC1LC_0LB0RD_0RE1LB_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1008_07 : ~halts (TM_from_str "1RB---_1RC1LC_0LC0RD_0RE0LA_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1008_08 : ~halts (TM_from_str "1RB---_1RC1LC_0LC0RD_0RE1LB_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1008_09 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0LG_1LE0RE_1RF1LA_1LB0RB_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0RD0RG_1RE0LE_1LF1RA_1RB0LB_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1008_10 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0LG_1LE0RE_1RF1LA_1LB0RB_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0RD0RG_1RE0LE_1LF1RA_1RB0LB_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1008_11 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0LG_1LE1RE_0RF0LF_0RD1LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0RD0RG_1RE1LE_0LF0RF_0LD1RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1008_12 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0RC_1RF1LE_0LF1LA_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0RD0LC_1LF1RE_0RF1RA_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1008_13 : ~halts (TM_from_str "1RB---_1RC1LC_0LD1RE_1LB0RC_0RF1RG_1RA1RB_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1008_14 : ~halts (TM_from_str "1RB---_1RC1LC_0LD1RE_1LB0RC_0RF1RG_1RA1RE_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

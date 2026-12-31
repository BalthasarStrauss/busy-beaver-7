(* SBC7_10670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10670_00 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD1RG_1RC1LE_---0LF_1RD1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10670_01 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10670_02 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD0LA_1RE0LE_0LF0RG_1LD1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10670_03 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD0LG_1RE0LE_0LF0RG_1LD1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10670_04 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD1LA_1RE0LE_0LF0RG_1LD1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10670_05 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD1LG_1RE0LE_0LF0RG_1LD1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10670_06 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD1RC_1LD1LE_1LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_0LD1LC_1RD1RE_1RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10670_07 : ~halts (TM_from_str "1RB1RB_1LA0RC_1LD0RA_1RE1LG_---1RF_1RG1RD_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10670_08 : ~halts (TM_from_str "1RB1RB_1LA0RC_1LD1RC_1LE1RB_1LB1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1RD1LC_1RE1LB_1RB1RF_0RE0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10670_09 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10670_10 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD1LF_1LE0LG_1LC0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1LD1RF_1RE0RG_1RC0RE_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10670_11 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD1LF_1LE1LG_1LC0LE_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1LD1RF_1RE1RG_1RC0RE_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10670_12 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD1LG_1LE1RB_1LG0LF_0LC---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1LD1RG_1RE1LB_1RG0RF_0RC---_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10670_13 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD1LG_1LE1RB_1RF0LF_0LC---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1LD1RG_1RE1LB_1LF0RF_0RC---_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10670_14 : ~halts (TM_from_str "1RB1RB_1LA1LC_0LE0LD_0RE---_0RF0LG_1LG1RE_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_0RE0RD_0LE---_0LF0RG_1RG1LE_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

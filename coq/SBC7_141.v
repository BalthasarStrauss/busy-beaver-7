(* SBC7_141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_141_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RB0LB_1RF---_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_141_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RG0LE_0RF1LG_1RA---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_141_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF0LD_1LA1LD_1RA1RG_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF0RD_1RA1RD_1LA1LG_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_141_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_1RE---_0RA0RB_1LG1LB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF1RD_1LE---_0LA0LB_1RG1RB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_141_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RD1RC_0LE---_1RF1LA_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_141_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_0RF0RE_1LC1LA_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_0LF0LE_1RC1RA_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_141_06 : ~halts (TM_from_str "1RB0LB_0LC0RF_0LF0RD_0RE0LB_1LC1LG_1RD1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_0RF0LD_0LE0RB_1RC1RG_1LD1RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_141_07 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1LC_0LE1LG_1LA0RC_1RB0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1RC_0RE1RG_1RA0LC_1LB0LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_141_08 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE1LD_0LB1LE_0RA0LF_1LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE1RD_0RB1RE_0LA0RF_1RG1LE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_141_09 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LA0RD_1LE0RF_1LF0RF_0RA1LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_141_10 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LA0RD_1RE---_0LE1LF_1LC1RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RA0LD_1LE---_0RE1RF_1RC1LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_141_11 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LC_1RE1LB_0RA0RF_0RF1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RC_1LE1RB_0LA0LF_0LF1LE_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_141_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1RC_1LE0LB_0RF0RF_0RA1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_141_13 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE0LD_1RC---_1LF1LB_1RB1LA_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE0RD_1LC---_1RF1RB_1LB1RA_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_141_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF0RC_1LA0RB_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF0LC_1RA0LB_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

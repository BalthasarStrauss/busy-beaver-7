(* SBC7_5292.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5292) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5292_00 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5292_01 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5292_02 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LE0LD_0LC1LG_0RF0LA_1RB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1RE0RD_0RC1RG_0LF0RA_1LB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5292_03 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LF0LD_1RE0LB_0RC0LB_0RG0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5292_04 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LF_1RA---_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RF_1LA---_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5292_05 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LF_1RA---_1LD0LG_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RF_1LA---_1RD0RG_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5292_06 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LF_1RA0LD_1LD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RF_1LA0RD_1RD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5292_07 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LF_1RA0RG_1LD1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RF_1LA0LG_1RD1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5292_08 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LF_1RA1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RF_1LA1LA_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5292_09 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LF_1RA1RC_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RF_1LA1LC_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5292_10 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LF_1RA1RE_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RF_1LA1LE_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5292_11 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LF_1RA1RG_1LD1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RF_1LA1LG_1RD1RB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5292_12 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LG_0LF---_0RC0LD_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RG_0RF---_0LC0RD_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5292_13 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LG_0RF---_0LC0RD_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RG_0LF---_0RC0LD_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5292_14 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB0LG_0RF---_0LC1LC_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0RB0RG_0LF---_0RC1RC_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
